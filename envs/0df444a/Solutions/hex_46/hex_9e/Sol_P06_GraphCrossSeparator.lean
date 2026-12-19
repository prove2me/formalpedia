-- Prove2me | solution 1 for P06_GraphCrossSeparator
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:30:19.459801+00:00
-- url     : https://prove2.me/submissions/bb25c398-47c2-4ff6-87fb-f4d23d90751d

import Definitions.hex_2f.hex_0f.Def_P06_GraphCrossSeparatorModel
import Theorems.hex_b9.hex_0e.Thm_P06_ActualANDPortEndpointBound
import Theorems.hex_2d.hex_db.Thm_P06_MarkedIncidenceSplit

open TreewidthEncoding TreewidthEncoding.ActualIncidenceSplit MarkedIncidence

namespace GraphCross
variable {V E W C : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    {s t : E → V} {i : V → W} {o : E → W} {clauses : C → List (W × Bool)}
    {vs : VarSide W} {cs : ClauseSide C}

private def revSide : Side → Side
  | .left => .right
  | .right => .left
  | .separator => .separator

private theorem revCard {X : Type*} [Fintype X] (d : X → Side) :
    Fintype.card (S (fun x => revSide (d x))) = Fintype.card (S d) := by
  have eq : (fun x => revSide (d x) = .separator) = (fun x => d x = .separator) := by
    funext x; cases d x <;> simp [revSide]
  exact Fintype.card_congr (Equiv.cast (congrArg Subtype eq))

omit [Fintype V] in
private theorem awayBound (exactAND : ActualPorts.ExactEncoding s t i o clauses)
    (l r : Side) (p : Side → Side)
    (pl : p l = .left) (pr : p r = .right)
    (vp : ValidSides (fun x => p (vs x)) (fun c => p (cs c)) clauses) :
    (away s t i o vs l r).card ≤ Fintype.card (S (fun x => p (vs x))) +
      Fintype.card (CS (fun c => p (cs c))) := by
  let T := away s t i o vs l r
  let f := (Fintype.equivFin ↥T).symm
  have chooseEdge (v : ↥T) : ∃ e, (vs (i (s e)) = l ∧ vs (o e) = l ∧ vs (i (t e)) = r) ∧ t e = v.val := by
    obtain ⟨e, he, h⟩ := Finset.mem_image.mp v.property
    exact ⟨e, (Finset.mem_filter.mp he).2, h⟩
  choose edge h using chooseEdge
  have bound := P06_ActualANDPortEndpointBound s t i o clauses _ _ vp exactAND
    (fun j => edge (f j))
    (fun j => (congrArg p (h (f j)).1.1).trans pl)
    (fun j => (congrArg p (h (f j)).1.2.1).trans pl)
    (fun j => (congrArg p (h (f j)).1.2.2).trans pr)
    (by
      intro j k heq
      apply f.injective
      exact Subtype.ext ((h (f j)).2.symm.trans (heq.trans (h (f k)).2)))
  simpa only [Fintype.card_coe] using bound

omit [DecidableEq W] in
private theorem bagBound {X : Type*} [Fintype X] {f : X → W} (hf : Function.Injective f)
    (d : VarSide W) : (Finset.univ.filter fun x => d (f x) = .separator).card ≤ Fintype.card (S d) := by
  let B := Finset.univ.filter fun x => d (f x) = .separator
  let g : ↥B → S d := fun x => ⟨f x.val, (Finset.mem_filter.mp x.property).2⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

private theorem bound (hi : Function.Injective i) (ho : Function.Injective o)
    (exactAND : ActualPorts.ExactEncoding s t i o clauses) (valid : ValidSides vs cs clauses) :
    (removed s t i o vs).card ≤ 5 * (Fintype.card (S vs) + Fintype.card (CS cs)) := by
  have oriented : ActualPorts.ExactEncoding (near s t i o vs) (far s t i o vs) i o clauses := by
    intro input output
    rw [exactAND input output]
    apply forall_congr'
    intro e
    unfold near far
    split <;> simp [Bool.and_comm]
  have flipValid : ValidSides (fun x => revSide (vs x)) (fun c => revSide (cs c)) clauses := by
    constructor
    · intro c hc x hx he
      apply valid.2 c _ x hx _
      · cases h : cs c <;> simp_all only [revSide, reduceCtorEq]
      · cases h : vs x <;> simp_all only [revSide, reduceCtorEq]
    · intro c hc x hx he
      apply valid.1 c _ x hx _
      · cases h : cs c <;> simp_all only [revSide, reduceCtorEq]
      · cases h : vs x <;> simp_all only [revSide, reduceCtorEq]
  have hl := awayBound (vs := vs) (cs := cs) oriented .left .right id rfl rfl valid
  have hr := awayBound (vs := vs) (cs := cs) oriented .right .left revSide rfl rfl flipValid
  rw [revCard vs, revCard cs] at hr
  have hv := bagBound hi vs
  have he := bagBound ho vs
  have combine {a b : Finset V} {m n : ℕ} (ha : a.card ≤ m) (hb : b.card ≤ n) :
      (a ∪ b).card ≤ m + n := (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)
  have image (g : E → V) :
      ((Finset.univ.filter fun e => vs (o e) = .separator).image g).card ≤ Fintype.card (S vs) :=
    Finset.card_image_le.trans he
  refine (combine (combine (combine (combine hv (image s)) (image t)) hl) hr).trans ?_
  have arith (x y : ℕ) : x + x + x + (x + y) + (x + y) ≤ 5 * (x + y) := by omega
  refine le_trans ?_ (arith (Fintype.card (S vs)) (Fintype.card (CS cs)))
  apply le_of_eq
  refine congrArg₂ Nat.add (congrArg₂ Nat.add rfl (congrArg₂ Nat.add ?_ ?_))
    (congrArg₂ Nat.add ?_ ?_)
  all_goals congr 1
  all_goals apply Subsingleton.elim

omit [Fintype W] [DecidableEq W] in
private theorem cut (s t : E → V) (i : V → W) (o : E → W) (vs : VarSide W) :
    let Z := removed s t i o vs
    Partition s t (outside i vs Z .left) Z (outside i vs Z .right) := by
  let Z := removed s t i o vs
  have bagV (v : V) (h : vs (i v) = .separator) : v ∈ Z := by
    simp [Z, removed, h]
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v hv; exact (Finset.mem_filter.mp hv).2.1
  · intro v hv hw
    exact Side.noConfusion (((Finset.mem_filter.mp hv).2.2).symm.trans (Finset.mem_filter.mp hw).2.2)
  · intro v hv hw; exact (Finset.mem_filter.mp hw).2.1 hv
  · ext v
    by_cases h : v ∈ Z
    · unfold Z at h
      simp [h]
    · have hn := mt (bagV v) h
      unfold Z at h
      cases he : vs (i v) <;> simp [outside, he, h] at hn ⊢
  · intro e
    have cross (l r : Side) (hs : vs (i (s e)) = l) (ht : vs (i (t e)) = r)
        (lr : (l = .left ∧ r = .right) ∨ (l = .right ∧ r = .left)) : s e ∈ Z ∨ t e ∈ Z := by
      have mem (a b : Side) (ha : vs (i (near s t i o vs e)) = a) (ho : vs (o e) = a)
          (hb : vs (i (far s t i o vs e)) = b) :
          far s t i o vs e ∈ away (near s t i o vs) (far s t i o vs) i o vs a b :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ho, hb⟩, rfl⟩
      have add (a b : Side) (h : (a = .left ∧ b = .right) ∨ (a = .right ∧ b = .left))
          (ha : vs (i (near s t i o vs e)) = a) (ho : vs (o e) = a)
          (hb : vs (i (far s t i o vs e)) = b) : far s t i o vs e ∈ Z := by
        have hm := mem a b ha ho hb
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Z, removed, hm]
      rcases lr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases ho : vs (o e) with
      | separator =>
        left
        have hm := Finset.mem_image_of_mem s (Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, show vs (o e) = .separator from ho⟩ :
          e ∈ Finset.univ.filter fun x => vs (o x) = .separator)
        simp [Z, removed, hm]
      | left =>
        have hm := add .left .right (Or.inl ⟨rfl,rfl⟩) (by simp [near, hs, ht, ho]) ho
          (by simp [far, hs, ht, ho])
        simp [far, hs, ho] at hm
        exact (by first | exact Or.inl hm | exact Or.inr hm)
      | right =>
        have hm := add .right .left (Or.inr ⟨rfl,rfl⟩) (by simp [near, hs, ht, ho]) ho
          (by simp [far, hs, ht, ho])
        simp [far, hs, ho] at hm
        exact (by first | exact Or.inl hm | exact Or.inr hm)
    simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ns,hs⟩,nt,ht⟩
      exact (cross _ _ hs ht (.inl ⟨rfl,rfl⟩)).elim ns nt
    · rintro ⟨⟨nt,ht⟩,ns,hs⟩
      exact (cross _ _ hs ht (.inr ⟨rfl,rfl⟩)).elim ns nt

end GraphCross

open GraphCross

theorem solution : GraphCross.Statement := by
  intro V E W C _ _ _ _ _ _ _ s t i o clauses hi ho exactAND
  constructor
  · intro vs cs valid
    exact ⟨cut s t i o vs, bound hi ho exactAND valid⟩
  intro I _ _ D A
  let f : V → W ⊕ C := fun v => .inl (i v)
  have inj : Function.Injective f := fun _ _ h => hi (Sum.inl.inj h)
  obtain ⟨root, left, right, cutG, hl, hr, size, valid, bits, _⟩ :=
    P06_MarkedIncidenceSplit clauses D (A.image f)
  let vs := varSide left (D.bags root)
  let Z := removed s t i o vs
  refine ⟨root, outside i vs Z .left, Z, outside i vs Z .right, cut s t i o vs,
    (bound hi ho exactAND valid).trans (Nat.mul_le_mul_left _ bits), size, ?_⟩
  have transfer (d : Side) (U : Finset (W ⊕ C)) (hU : ∀ v, vs (i v) = d → f v ∈ U)
      (h : 3 * (U ∩ A.image f).card ≤ 2 * (A.image f).card) :
      3 * (outside i vs Z d ∩ A).card ≤ 2 * A.card := by
    have sub : (outside i vs Z d ∩ A).image f ⊆ U ∩ A.image f := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hv, ha⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨hU v (Finset.mem_filter.mp hv).2.2, Finset.mem_image_of_mem f ha⟩
    have he := (Nat.mul_le_mul_left 3 (Finset.card_le_card sub)).trans h
    simpa only [Finset.card_image_of_injective _ inj] using he
  refine ⟨transfer _ left ?_ hl, transfer _ right ?_ hr⟩
  · intro v h
    change side left (D.bags root) (f v) = .left at h
    unfold side at h
    split_ifs at h; assumption
  · intro v h
    have all : f v ∈ left ∪ D.bags root ∪ right := cutG.2.2.2.1.symm ▸ Finset.mem_univ _
    change side left (D.bags root) (f v) = .right at h
    unfold side at h
    split_ifs at h with a b
    simpa [a, b] using all

#print axioms solution
