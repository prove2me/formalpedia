-- Prove2me | solution 1 for CountingLLL.DetCount.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T22:58:28.069683+00:00
-- url     : https://prove2.me/submissions/3f85b75b-2819-47bd-8f2f-ae7e4d989b36

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite

open scoped BigOperators

set_option autoImplicit false

theorem solution {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (Δ : ℕ) (hΔpos : 1 ≤ Δ) (hΔ : ∀ u, G.degree u ≤ Δ) (v : V) (t : ℕ) (ht : 1 ≤ t) :
    {S : Finset V | v ∈ S ∧ S.card = t ∧ (G.induce (S : Set V)).Connected}.Finite ∧
    (({S : Finset V | v ∈ S ∧ S.card = t ∧ (G.induce (S : Set V)).Connected}.ncard : ℕ) : ℝ) ≤
      ((t : ℝ) ^ (t-1) / (Nat.factorial t : ℝ)) * (Δ : ℝ) ^ (t-1) := by
  classical
  let C : Set (Finset V) := {S | v ∈ S ∧ S.card = t ∧ (G.induce (S : Set V)).Connected}
  change C.Finite ∧ (C.ncard : ℝ) ≤ _
  have ports (x : V) : ∃ g : Fin Δ → V, ∀ y, G.Adj x y → ∃ i, g i = y := by
    let E := Fintype.equivFin ↥(G.neighborFinset x)
    have hn : Fintype.card ↥(G.neighborFinset x) ≤ Δ := by
      rw [Fintype.card_coe]
      first | exact hΔ x | simpa using hΔ x | simpa [SimpleGraph.degree] using hΔ x
    let g (i : Fin Δ) : V := if h : i.val < Fintype.card ↥(G.neighborFinset x) then (E.symm ⟨i.val,h⟩).val else v
    refine ⟨g, ?_⟩
    intro y hy
    let y' : ↥(G.neighborFinset x) := ⟨y, by first | simpa using hy | simpa only [SimpleGraph.mem_neighborFinset] using hy⟩
    let i := E y'
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hn⟩, ?_⟩
    change (if h : i.val < Fintype.card ↥(G.neighborFinset x) then (E.symm ⟨i.val,h⟩).val else v) = y
    rw [dif_pos i.isLt] <;> exact congrArg Subtype.val (E.symm_apply_apply y')
  let step (x : V) := (ports x).choose
  have step_spec (x y : V) (h : G.Adj x y) : ∃ i, step x i = y := (ports x).choose_spec y h
  let pick (A B : Finset (Fin t)) : Fin t :=
    if h : ∃ a, a ∈ A ∧ a ∉ B then h.choose else ⟨0, by omega⟩
  have pick_ok (A B : Finset (Fin t)) (h : ∃ a, a ∈ A ∧ a ∉ B) :
      pick A B ∈ A ∧ pick A B ∉ B := by
    simpa only [pick, dif_pos h] using h.choose_spec
  let pars (l : List (Fin t × Fin Δ)) : Finset (Fin t) := (l.map Prod.fst).toFinset
  have pars_cons (e : Fin t × Fin Δ) (l : List (Fin t × Fin Δ)) :
      pars (e :: l) = insert e.1 (pars l) := by simp [pars]
  let dec : List (Fin t × Fin Δ) → Finset (Fin t) → Fin t → V :=
    List.rec (motive := fun _ : List (Fin t × Fin Δ) => Finset (Fin t) → Fin t → V) (fun _ _ => v)
      (fun e l ih A a =>
        let b := pick A (pars (e :: l))
        if a = b then step (ih (A.erase b) e.1) e.2 else ih (A.erase b) a)
  have dec_cons (e : Fin t × Fin Δ) (l : List (Fin t × Fin Δ)) (A : Finset (Fin t)) (a : Fin t) :
      dec (e :: l) A a = (if a = pick A (pars (e :: l)) then
        step (dec l (A.erase (pick A (pars (e :: l)))) e.1) e.2
        else dec l (A.erase (pick A (pars (e :: l)))) a) := rfl
  have build (f : Fin t → V) (r : Fin t) (p : Fin t → Fin t) (d : Fin t → ℕ)
      (hv : f r = v) (hd : ∀ a, a ≠ r → d (p a) < d a)
      (he : ∀ a, a ≠ r → G.Adj (f (p a)) (f a)) (n : ℕ) :
      ∀ A : Finset (Fin t), A.card = n → r ∈ A → (∀ a ∈ A, a ≠ r → p a ∈ A) →
        ∃ l : List (Fin t × Fin Δ), l.length + 1 = A.card ∧
          pars l = (A.erase r).image p ∧ ∀ a ∈ A, dec l A a = f a := by
    induction n with
    | zero =>
      intro A hn hr _
      have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨r,hr⟩)
      omega
    | succ n ih =>
      intro A hn hr hc
      by_cases hne : (A.erase r).Nonempty
      · let P := (A.erase r).image p
        have hrP : r ∈ P := by
          have hex : ∃ k : ℕ, ∃ x ∈ A.erase r, d x = k := by
            obtain ⟨x,hx⟩ := hne
            exact ⟨d x,x,hx,rfl⟩
          obtain ⟨x,hx,hk⟩ := Nat.find_spec hex
          obtain ⟨hxr,hxA⟩ := Finset.mem_erase.mp hx
          have hp : p x = r := by
            by_contra h
            have hy : p x ∈ A.erase r := Finset.mem_erase.mpr ⟨h,hc x hxA hxr⟩
            have hh : Nat.find hex ≤ d (p x) := Nat.find_min' hex ⟨p x,hy,rfl⟩
            have hh' := hd x hxr
            omega
          exact Finset.mem_image.mpr ⟨x,hx,hp⟩
        have hle : P.card ≤ (A.erase r).card := Finset.card_image_le
        have her := Finset.card_erase_of_mem hr
        have hex : ∃ a, a ∈ A ∧ a ∉ P := by
          by_contra h
          have hs : A ⊆ P := by
            intro a ha
            by_contra hp
            exact h ⟨a,ha,hp⟩
          have hle' := Finset.card_le_card hs
          omega
        let b := pick A P
        have hb : b ∈ A ∧ b ∉ P := pick_ok A P hex
        have hbr : b ≠ r := by
          intro h
          exact hb.2 (by simpa only [h] using hrP)
        have np (x : Fin t) (hx : x ∈ A) (hxr : x ≠ r) : p x ≠ b :=
          fun h => hb.2 (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxr,hx⟩, h⟩)
        have hsmall : (A.erase b).card = n := by
          have hh := Finset.card_erase_of_mem hb.1
          omega
        obtain ⟨l,hl,hp,hf⟩ := ih (A.erase b) hsmall (Finset.mem_erase.mpr ⟨Ne.symm hbr,hr⟩) (by
          intro x hx hxr
          have hxA := (Finset.mem_erase.mp hx).2
          exact Finset.mem_erase.mpr ⟨np x hxA hxr,hc x hxA hxr⟩)
        have hpb : p b ∈ A.erase b := Finset.mem_erase.mpr ⟨np b hb.1 hbr,hc b hb.1 hbr⟩
        obtain ⟨i,hi⟩ := step_spec _ _ (he b hbr)
        have hpar : pars ((p b,i) :: l) = P := by
          rw [pars_cons, hp]
          change insert (p b) (((A.erase b).erase r).image p) = (A.erase r).image p
          apply Finset.ext
          intro x
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro (hx | ⟨z,⟨hzr,hzb,hz⟩,hx⟩)
            · exact ⟨b,⟨hbr,hb.1⟩,hx.symm⟩
            · exact ⟨z,⟨hzr,hz⟩,hx⟩
          · rintro ⟨z,⟨hzr,hz⟩,hx⟩
            by_cases hzb : z = b
            · subst z
              exact Or.inl hx.symm
            · exact Or.inr ⟨z,⟨hzr,hzb,hz⟩,hx⟩
        refine ⟨(p b,i) :: l, ?_, hpar, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro x hx
          rw [dec_cons,hpar]
          change (if x = b then step (dec l (A.erase b) (p b)) i else dec l (A.erase b) x) = f x
          by_cases h : x = b
          · subst x
            rw [if_pos rfl, hf (p b) hpb]
            exact hi
          · rw [if_neg h]
            exact hf x (Finset.mem_erase.mpr ⟨h,hx⟩)
      · have hsing : A = {r} := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra h
            exact hne ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩⟩
          · rintro rfl
            exact hr
        subst A
        refine ⟨[], by simp, by simp [pars], ?_⟩
        intro a ha
        have ha' : a = r := Finset.mem_singleton.mp ha
        subst a
        exact hv.symm
  have lists (n : ℕ) : ∃ R : Fin ((t*Δ)^n) → List (Fin t × Fin Δ),
      ∀ l : List (Fin t × Fin Δ), l.length = n → ∃ i, R i = l := by
    induction n with
    | zero =>
      refine ⟨fun _ => [], ?_⟩
      intro l hl
      cases l with
      | nil => exact ⟨⟨0,by simp⟩,rfl⟩
      | cons e l => simp at hl
    | succ n ih =>
      obtain ⟨R,hR⟩ := ih
      let E : Fin ((t*Δ)^(n+1)) ≃ (Fin ((t*Δ)^n) × (Fin t × Fin Δ)) :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod, pow_succ])
      refine ⟨fun i => (E i).2 :: R (E i).1, ?_⟩
      intro l hl
      cases l with
      | nil => simp at hl
      | cons e l =>
        obtain ⟨i,hi⟩ := hR l (Nat.succ.inj hl)
        exact ⟨E.symm (i,e), by simp only [Equiv.apply_symm_apply, hi]⟩
  obtain ⟨read,hread⟩ := lists (t-1)
  have many (n : ℕ) : ∃ g : Fin n.factorial → Equiv.Perm (Fin n), Function.Injective g := by
    first
    | let e : Fin n.factorial ≃ Equiv.Perm (Fin n) := Fintype.equivOfCardEq (by simp [Fintype.card_perm])
      exact ⟨e,e.injective⟩
    | induction n with
      | zero =>
        refine ⟨fun _ => Equiv.refl _, ?_⟩
        change Function.Injective (fun _ : Fin 1 => Equiv.refl (Fin 0))
        exact fun a b _ => Subsingleton.elim a b
      | succ n ih =>
        obtain ⟨g,hg⟩ := ih
        let K : Fin ((n+1).factorial) ≃ (Fin (n+1) × Fin n.factorial) :=
          Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.factorial_succ, Nat.mul_comm])
        let E : Fin (n+1) ≃ (Unit ⊕ Fin n) := Fintype.equivOfCardEq (by simp [Fintype.card_sum, Nat.add_comm])
        let b := E.symm (Sum.inl ())
        let make (a : Fin (n+1)) (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
          ((E.trans ((Equiv.refl Unit).sumCongr q)).trans E.symm).trans (Equiv.swap b a)
        have mb (a : Fin (n+1)) (q : Equiv.Perm (Fin n)) : make a q b = a := by
          have hh : E b = Sum.inl () := E.apply_symm_apply _
          change Equiv.swap b a (E.symm (((Equiv.refl Unit).sumCongr q) (E b))) = a
          rw [hh] <;> exact Equiv.swap_apply_left b a
        have mr (a : Fin (n+1)) (q : Equiv.Perm (Fin n)) (i : Fin n) :
            make a q (E.symm (Sum.inr i)) = Equiv.swap b a (E.symm (Sum.inr (q i))) := by simp [make]
        have inj : Function.Injective (fun z : Fin (n+1) × Equiv.Perm (Fin n) => make z.1 z.2) := by
          rintro ⟨a,p⟩ ⟨a',q⟩ he
          change make a p = make a' q at he
          have hab : a = a' := (mb a p).symm.trans ((congrArg (fun e : Equiv.Perm (Fin (n+1)) => e b) he).trans (mb a' q))
          subst a'
          have hpq : p = q := by
            apply Equiv.ext
            intro i
            have hh := (mr a p i).symm.trans ((congrArg (fun e : Equiv.Perm (Fin (n+1)) => e (E.symm (Sum.inr i))) he).trans (mr a q i))
            exact Sum.inr.inj (E.symm.injective ((Equiv.swap b a).injective hh))
          rw [hpq]
        refine ⟨fun i => make (K i).1 (g (K i).2), ?_⟩
        intro i j hij
        have hh : ((K i).1,g (K i).2) = ((K j).1,g (K j).2) := inj hij
        have h1 := congrArg (fun z : Fin (n+1) × Equiv.Perm (Fin n) => z.1) hh
        have h2 := congrArg (fun z : Fin (n+1) × Equiv.Perm (Fin n) => z.2) hh
        exact K.injective (Prod.ext h1 (hg h2))
  obtain ⟨perm,hperm⟩ := many t
  let lab (s : C) : Fin t ≃ ↥(s.val) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_coe] using s.property.2.1.symm)
  let names (z : C × Fin t.factorial) : Fin t ≃ ↥(z.1.val) := (perm z.2).trans (lab z.1)
  let vals (z : C × Fin t.factorial) (i : Fin t) : V := (names z i).val
  have hmem (z : C × Fin t.factorial) (x : V) : x ∈ z.1.val ↔ ∃ i, vals z i = x := by
    constructor
    · intro hx
      refine ⟨(names z).symm ⟨x,hx⟩, ?_⟩
      simp [vals]
    · rintro ⟨i,rfl⟩
      exact (names z i).property
  have vals_inj : Function.Injective vals := by
    rintro ⟨s,k⟩ ⟨s',k'⟩ he
    have hss : s = s' := by
      apply Subtype.ext
      apply Finset.ext
      intro x
      calc
        x ∈ s.val ↔ ∃ i, vals (s,k) i = x := hmem (s,k) x
        _ ↔ ∃ i, vals (s',k') i = x := by rw [he]
        _ ↔ x ∈ s'.val := (hmem (s',k') x).symm
    subst s'
    have hkk : k = k' := by
      apply hperm
      apply Equiv.ext
      intro i
      apply (lab s).injective
      apply Subtype.ext
      exact congrFun he i
    rw [hkk]
  have cover (z : C × Fin t.factorial) : ∃ i : Fin ((t*Δ)^(t-1)), dec (read i) Finset.univ = vals z := by
    let E := names z
    let H := G.induce (z.1.val : Set V)
    let root : ↥(z.1.val) := ⟨v,z.1.property.1⟩
    let r := E.symm root
    have hv : vals z r = v := by
      change (E (E.symm root)).val = v
      rw [E.apply_symm_apply]
    have con : H.Connected := z.1.property.2.2
    have walks (x : ↥(z.1.val)) : Nonempty (H.Walk x root) := by
      first | exact con.preconnected x root | exact con x root | exact con.1 x root
    let wp (x : ↥(z.1.val)) (n : ℕ) : Prop := ∃ w : H.Walk x root, w.length = n
    have ex (x : ↥(z.1.val)) : ∃ n, wp x n := by
      obtain ⟨w⟩ := walks x
      exact ⟨w.length,w,rfl⟩
    let d (x : ↥(z.1.val)) := Nat.find (ex x)
    have dmin (x : ↥(z.1.val)) (w : H.Walk x root) : d x ≤ w.length :=
      Nat.find_min' (ex x) (show wp x w.length from ⟨w,rfl⟩)
    have peel {x y : ↥(z.1.val)} (w : H.Walk x y) (hne : x ≠ y) :
        ∃ a, H.Adj x a ∧ ∃ q : H.Walk a y, q.length < w.length := by
      cases w with
      | nil => exact (hne rfl).elim
      | cons h q => exact ⟨_,h,q,by simp⟩
    have down (i : Fin t) (h : i ≠ r) : ∃ j, d (E j) < d (E i) ∧ G.Adj (vals z j) (vals z i) := by
      have hne : E i ≠ root := by
        intro hh
        apply h
        change i = E.symm root
        rw [← hh, E.symm_apply_apply]
      obtain ⟨w,hw⟩ : ∃ w : H.Walk (E i) root, w.length = d (E i) := Nat.find_spec (ex (E i))
      obtain ⟨a,ha,q,hq⟩ := peel w hne
      refine ⟨E.symm a, ?_, ?_⟩
      · rw [E.apply_symm_apply, ← hw]
        exact lt_of_le_of_lt (dmin a q) hq
      · change G.Adj (E (E.symm a)).val (E i).val
        rw [E.apply_symm_apply]
        change H.Adj a (E i)
        first | exact ha.symm | exact H.symm.symm _ _ ha | exact H.symm.symm ha | exact H.adj_comm.mp ha
    let parent (i : Fin t) : Fin t := if h : i ≠ r then (down i h).choose else r
    have hp (i : Fin t) (h : i ≠ r) :
        d (E (parent i)) < d (E i) ∧ G.Adj (vals z (parent i)) (vals z i) := by
      simpa only [parent, dif_pos h] using (down i h).choose_spec
    obtain ⟨l,hl,_,hf⟩ := build (vals z) r parent (fun i => d (E i)) hv
      (fun i h => (hp i h).1) (fun i h => (hp i h).2) t Finset.univ (by simp)
      (Finset.mem_univ _) (fun a _ _ => Finset.mem_univ _)
    have hl' : l.length + 1 = t := by simpa using hl
    obtain ⟨j,hj⟩ := hread l (by omega)
    refine ⟨j, ?_⟩
    rw [hj]
    exact funext (fun i => hf i (Finset.mem_univ i))
  let enc (z : C × Fin t.factorial) := (cover z).choose
  have henc (z : C × Fin t.factorial) : dec (read (enc z)) Finset.univ = vals z := (cover z).choose_spec
  have inj : Function.Injective enc := by
    intro x y h
    apply vals_inj
    rw [← henc x, ← henc y, h]
  let k0 : Fin t.factorial := ⟨0,Nat.factorial_pos t⟩
  have e0 : Function.Injective (fun s : C => enc (s,k0)) := by
    intro a b h
    have hh : (a,k0) = (b,k0) := inj h
    exact congrArg Prod.fst hh
  letI : Finite C := Finite.of_injective _ e0
  have hC : C.Finite := Set.toFinite C
  letI : Fintype C := Fintype.ofFinite C
  have hsize : C.ncard = Fintype.card C := by
    first
    | exact Nat.card_eq_fintype_card
    | simpa only [Set.ncard_def, Nat.card_eq_fintype_card]
    | rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    | simpa using (Set.ncard_eq_toFinset_card' C)
    | calc
        C.ncard = (C.toFinset : Set (Finset V)).ncard := by simp
        _ = C.toFinset.card := Set.ncard_coe_finset _
        _ = _ := by first | exact Set.toFinset_card _ | simp
  have hn : C.ncard * t.factorial ≤ (t*Δ)^(t-1) := by
    rw [hsize]
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective enc inj
  have hreal : (C.ncard : ℝ) * (t.factorial : ℝ) ≤ ((t : ℝ) * (Δ : ℝ))^(t-1) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  refine ⟨hC, ?_⟩
  calc
    (C.ncard : ℝ) ≤ ((t : ℝ) * (Δ : ℝ))^(t-1) / (t.factorial : ℝ) := (le_div_iff₀ hpos).2 hreal
    _ = _ := by simp only [mul_pow, div_eq_mul_inv] <;> ring
