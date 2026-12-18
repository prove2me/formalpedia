-- Prove2me | solution 1 for KidneyCore.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:54:40.572969+00:00
-- url     : https://prove2.me/submissions/e21b2b42-90f2-49cc-a7b4-5ef26db82cd1

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

open MeasureTheory KidneyCore Classical
noncomputable section

namespace KL4

theorem compl_indep {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ι → Prop) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hprod : ∀ S : Finset ι, (∀ i ∈ S, good i) → μ (⋂ i ∈ S, A i) = ∏ i ∈ S, μ (A i))
    (D : κ → Finset ι) (hDg : ∀ k, ∀ i ∈ D k, good i) :
    ∀ (T : Finset κ) (S : Finset ι), (∀ i ∈ S, good i) →
      (∀ k ∈ T, Disjoint S (D k)) → (Set.PairwiseDisjoint ↑T D) →
      μ ((⋂ i ∈ S, A i) ∩ ⋂ k ∈ T, (⋂ i ∈ D k, A i)ᶜ) =
        (∏ i ∈ S, μ (A i)) * ∏ k ∈ T, (1 - ∏ i ∈ D k, μ (A i)) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro S hS _ _; simp [hprod S hS]
  | insert k T hk ih =>
    intro S hS hdisj hpw
    have hpw' : Set.PairwiseDisjoint ↑T D := hpw.subset (by simp)
    set F := (⋂ i ∈ S, A i) ∩ ⋂ j ∈ T, (⋂ i ∈ D j, A i)ᶜ with hFdef
    set C := ⋂ i ∈ D k, A i with hCdef
    have hF : μ F = (∏ i ∈ S, μ (A i)) * ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i)) :=
      ih S hS (fun j hj => hdisj j (Finset.mem_insert_of_mem hj)) hpw'
    have hSD : Disjoint S (D k) := hdisj k (Finset.mem_insert_self _ _)
    have hFC : μ (F ∩ C) = (∏ i ∈ S, μ (A i)) * (∏ i ∈ D k, μ (A i)) *
        ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i)) := by
      have h := ih (S ∪ D k) (by
          intro i hi; rcases Finset.mem_union.1 hi with h | h
          exacts [hS i h, hDg k i h]) (by
          intro j hj; rw [Finset.disjoint_union_left]
          exact ⟨hdisj j (Finset.mem_insert_of_mem hj),
            hpw (Finset.mem_insert_self k T) (Finset.mem_insert_of_mem hj)
              (by rintro rfl; exact hk hj)⟩) hpw'
      rw [Finset.prod_union hSD] at h
      rw [← h]; congr 1; ext ω
      simp only [F, C, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i hi => hi.elim (h1 i) (h3 i), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun i hi => h1 i (Or.inl hi), h2⟩, fun i hi => h1 i (Or.inr hi)⟩
    have hsplit : μ (F ∩ C) + μ (F \ C) = μ F :=
      measure_inter_add_diff F (Finset.measurableSet_biInter _ fun i _ => hA i)
    have hset : (⋂ i ∈ S, A i) ∩ ⋂ j ∈ insert k T, (⋂ i ∈ D j, A i)ᶜ = F \ C := by
      ext ω
      simp only [F, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_diff, Finset.mem_insert,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j hj => h2 j (Or.inr hj)⟩, h2 k (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun j hj => hj.elim (fun h => h ▸ h3) (h2 j)⟩
    rw [hset, Finset.prod_insert hk]
    have hfin : μ (F ∩ C) ≠ ⊤ := measure_ne_top _ _
    have hdiff : μ (F \ C) = μ F - μ (F ∩ C) := by
      rw [← hsplit, ENNReal.add_sub_cancel_left hfin]
    rw [hdiff, hF, hFC]
    set a := ∏ i ∈ S, μ (A i)
    set c := ∏ i ∈ D k, μ (A i)
    set P := ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i))
    have ha : a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have hc : c ≠ ⊤ := ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have hP : P ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.sub_ne_top ENNReal.one_ne_top
    rw [mul_comm (1 - c) P, ← mul_assoc, ENNReal.mul_sub (fun _ _ => ENNReal.mul_ne_top ha hP), mul_one]
    ring_nf


section Model

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)

def rnd (e : V × V) : Prop := e.1 ≠ e.2 ∧ M.hasRealDonor e.1 ∧ M.utilityBearing e.2
def A (e : V × V) : Set Ω := {ω | M.edge ω e.1 e.2}
def Mut (u v : V) : Set Ω := {ω | M.edge ω u v ∧ M.edge ω v u}
def D (u v : V) : Finset (V × V) := ({(u, v), (v, u)} : Finset (V × V)).filter (rnd M)
def fac (x y : V) : ℝ := if M.utilityBearing y then M.arcProb (M.group x) (M.group y) else 1
def q (u v : V) : ℝ := fac M u v * fac M v u

theorem arc_cases (x y : V) (h : x ≠ y) :
    (¬ M.utilityBearing y ∧ A M (x, y) = Set.univ) ∨
    (M.utilityBearing y ∧ ¬ M.hasRealDonor x ∧ A M (x, y) = ∅) ∨ rnd M (x, y) := by
  by_cases hU : M.utilityBearing y
  · by_cases hD : M.hasRealDonor x
    · exact Or.inr (Or.inr ⟨h, hD, hU⟩)
    · refine Or.inr (Or.inl ⟨hU, hD, ?_⟩)
      ext ω; simp only [A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact M.dummy_donor_only_targets_dummy x y h hD hU ω
  · refine Or.inl ⟨hU, ?_⟩
    ext ω; simp only [A, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact M.deterministic_dummy_target x y h hU ω

theorem prod_axiom (S : Finset (V × V)) (hS : ∀ e ∈ S, rnd M e) :
    M.μ (⋂ e ∈ S, A M e) = ∏ e ∈ S, M.μ (A M e) := by
  have h := M.independent_random_arcs S hS
  have : (⋂ e ∈ S, A M e) = {ω | ∀ e ∈ S, M.edge ω e.1 e.2} := by
    ext ω; simp [A]
  rw [this, h]; rfl

theorem fac_eq_zero (x y : V) (hU : M.utilityBearing y) (hD : ¬ M.hasRealDonor x) :
    fac M x y = 0 := by
  simp [fac, hU, M.dummy_donor_group_zero x hD]

theorem meas_A (x y : V) (h : rnd M (x, y)) : M.μ (A M (x, y)) = ENNReal.ofReal (fac M x y) := by
  rw [fac, if_pos h.2.2]
  exact M.random_arc_probability x y h.1 h.2.1 h.2.2

theorem mem_biInter_D (u v : V) (huv : u ≠ v) (ω : Ω) :
    ω ∈ (⋂ e ∈ D M u v, A M e) ↔ ((rnd M (u, v) → ω ∈ A M (u, v)) ∧
      (rnd M (v, u) → ω ∈ A M (v, u))) := by
  simp only [D, Set.mem_iInter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h; exact ⟨fun hr => h _ ⟨Or.inl rfl, hr⟩, fun hr => h _ ⟨Or.inr rfl, hr⟩⟩
  · rintro ⟨h1, h2⟩ e ⟨he | he, hr⟩ <;> subst he
    exacts [h1 hr, h2 hr]

theorem arc_or (x y : V) (h : x ≠ y) :
    A M (x, y) = ∅ ∨ ∀ ω, (ω ∈ A M (x, y) ↔ (rnd M (x, y) → ω ∈ A M (x, y))) := by
  rcases arc_cases M x y h with ⟨h1, h1'⟩ | ⟨_, _, h1''⟩ | h1
  · right; intro ω; rw [h1']; simp
  · left; exact h1''
  · right; intro ω; exact ⟨fun h _ => h, fun h' => h' h1⟩

theorem mut_eq (u v : V) (huv : u ≠ v) :
    Mut M u v = ∅ ∨ Mut M u v = ⋂ e ∈ D M u v, A M e := by
  have hm : Mut M u v = A M (u, v) ∩ A M (v, u) := rfl
  rcases arc_or M u v huv with h1 | h1
  · left; rw [hm, h1, Set.empty_inter]
  rcases arc_or M v u huv.symm with h2 | h2
  · left; rw [hm, h2, Set.inter_empty]
  right; ext ω
  rw [mem_biInter_D M u v huv, hm, Set.mem_inter_iff, ← h1 ω, ← h2 ω]

theorem fac_nonneg (x y : V) : 0 ≤ fac M x y := by
  unfold fac; split_ifs
  · exact (M.arc_prob_range _ _).1
  · exact zero_le_one

theorem fac_le_one (x y : V) : fac M x y ≤ 1 := by
  unfold fac; split_ifs
  · exact (M.arc_prob_range _ _).2
  · exact le_rfl

theorem arc_cases' (x y : V) (h : x ≠ y) :
    (A M (x, y) = ∅ ∧ fac M x y = 0) ∨ (A M (x, y) = Set.univ ∧ fac M x y = 1) ∨
    (rnd M (x, y) ∧ M.μ (A M (x, y)) = ENNReal.ofReal (fac M x y)) := by
  rcases arc_cases M x y h with ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩ | h1
  · exact Or.inr (Or.inl ⟨h1', by simp [fac, h1]⟩)
  · exact Or.inl ⟨h1'', fac_eq_zero M x y h1 h1'⟩
  · exact Or.inr (Or.inr ⟨h1, meas_A M x y h1⟩)

theorem mut_meas [IsProbabilityMeasure M.μ] (u v : V) (huv : u ≠ v) :
    M.μ (Mut M u v) = ENNReal.ofReal (q M u v) := by
  have hm : Mut M u v = A M (u, v) ∩ A M (v, u) := rfl
  unfold q
  rcases arc_cases' M u v huv with ⟨h1, f1⟩ | ⟨h1, f1⟩ | ⟨r1, m1⟩
  · rw [hm, h1, f1]; simp
  all_goals rcases arc_cases' M v u huv.symm with ⟨h2, f2⟩ | ⟨h2, f2⟩ | ⟨r2, m2⟩
  · rw [hm, h2, f2]; simp
  · rw [hm, h1, h2, f1, f2]; simp
  · rw [hm, h1, f1, Set.univ_inter, one_mul, m2]
  · rw [hm, h2, f2]; simp
  · rw [hm, h2, f2, Set.inter_univ, mul_one, m1]
  · have hne : (u, v) ≠ (v, u) := by simp [huv]
    have hS : ∀ e ∈ ({(u, v), (v, u)} : Finset (V × V)), rnd M e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl; exacts [r1, r2]
    have h := prod_axiom M _ hS
    rw [Finset.prod_pair hne, m1, m2, ← ENNReal.ofReal_mul (fac_nonneg M u v)] at h
    rw [← h, hm]; congr 1; ext ω; simp

def cls (v : V) : Φ × Bool := (M.group v, decide (M.utilityBearing v))

theorem fac_congr (x x' y y' : V) (hx : cls M x = cls M x') (hy : cls M y = cls M y') :
    fac M x y = fac M x' y' := by
  simp only [cls, Prod.mk.injEq, decide_eq_decide] at hx hy
  unfold fac; rw [hx.1, hy.1]; simp only [hy.2]

theorem q_congr (u u' v v' : V) (hu : cls M u = cls M u') (hv : cls M v = cls M v') :
    q M u v = q M u' v' := by
  unfold q; rw [fac_congr M u u' v v' hu hv, fac_congr M v v' u u' hv hu]

theorem fac_ge (p : ℝ) (hp1 : p ≤ 1) (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (x y : V) (h : 0 < fac M x y) : p ≤ fac M x y := by
  unfold fac at *; split_ifs at * with hU
  · exact hpmin _ _ h
  · exact hp1

theorem q_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (u v : V) (h : 0 < q M u v) : p ^ 2 ≤ q M u v := by
  unfold q at *
  have h1 := fac_nonneg M u v
  have h2 := fac_nonneg M v u
  have hp1' : 0 < fac M u v := lt_of_le_of_ne h1 (by rintro h'; rw [← h'] at h; simp at h)
  have hp2' : 0 < fac M v u := lt_of_le_of_ne h2 (by rintro h'; rw [← h'] at h; simp at h)
  rw [sq]
  exact mul_le_mul (fac_ge M p hp1 hpmin u v hp1') (fac_ge M p hp1 hpmin v u hp2') hp0.le h1

def Bset (ℓ : ℕ) (f : Fin ℓ → V × V) : Set Ω :=
  {ω | (∀ a, ω ∈ Mut M (f a).1 (f a).2) ∧ ∀ a b, a ≠ b → ω ∉ Mut M (f a).1 (f b).2}

theorem mem_D {u v : V} {e : V × V} (h : e ∈ D M u v) : e = (u, v) ∨ e = (v, u) := by
  simp only [D, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h
  exact h.1

theorem coll_bound [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.μ]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (ℓ : ℕ) (f : Fin ℓ → V × V) (a0 : Fin ℓ)
    (hx : ∀ a b, (f a).1 = (f b).1 → a = b) (hy : ∀ a b, (f a).2 = (f b).2 → a = b)
    (hxy : ∀ a b, (f a).1 ≠ (f b).2)
    (hcls : ∀ a, cls M (f a).1 = cls M (f a0).1 ∧ cls M (f a).2 = cls M (f a0).2) :
    M.μ (Bset M ℓ f) ≤ (1 - ENNReal.ofReal (p ^ 2)) ^ (ℓ * (ℓ - 1)) := by
  set q0 := q M (f a0).1 (f a0).2 with hq0
  by_cases h0 : q0 ≤ 0
  · have : M.μ (Bset M ℓ f) ≤ M.μ (Mut M (f a0).1 (f a0).2) :=
      measure_mono fun ω h => h.1 a0
    rw [mut_meas M _ _ (hxy a0 a0), ← hq0, ENNReal.ofReal_of_nonpos h0] at this
    exact this.trans (by simp)
  push_neg at h0
  have hqk : ∀ a b, q M (f a).1 (f b).2 = q0 := fun a b =>
    q_congr M _ _ _ _ (hcls a).1 (hcls b).2
  have hmeask : ∀ a b, M.μ (Mut M (f a).1 (f b).2) = ENNReal.ofReal q0 := fun a b => by
    rw [mut_meas M _ _ (hxy a b), hqk]
  set T : Finset (Fin ℓ × Fin ℓ) := (Finset.univ : Finset (Fin ℓ)).offDiag
  set Dk : Fin ℓ × Fin ℓ → Finset (V × V) := fun k => D M (f k.1).1 (f k.2).2
  have hmutD : ∀ k : Fin ℓ × Fin ℓ, Mut M (f k.1).1 (f k.2).2 = ⋂ e ∈ Dk k, A M e := by
    intro k
    rcases mut_eq M _ _ (hxy k.1 k.2) with h | h
    · exfalso; have := hmeask k.1 k.2; rw [h, measure_empty] at this
      exact (ENNReal.ofReal_pos.2 h0).ne' this.symm
    · exact h
  have hA : ∀ e, MeasurableSet (A M e) := fun e => (Set.toFinite _).measurableSet
  have hDg : ∀ k, ∀ e ∈ Dk k, rnd M e := by
    intro k e he; simp only [Dk, D, Finset.mem_filter] at he; exact he.2
  have hpw : Set.PairwiseDisjoint ↑T Dk := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.2 fun e he he' => hne ?_
    rcases mem_D M he with rfl | rfl <;> rcases mem_D M he' with h | h <;>
      simp only [Prod.mk.injEq] at h
    · exact Prod.ext (hx _ _ h.1) (hy _ _ h.2)
    · exact absurd h.1 (hxy _ _)
    · exact absurd h.1.symm (hxy _ _)
    · exact Prod.ext (hx _ _ h.2) (hy _ _ h.1)
  have hci := compl_indep M.μ (rnd M) (A M) hA (prod_axiom M) Dk hDg T ∅ (by simp) (by simp) hpw
  have hsub : Bset M ℓ f ⊆ (⋂ e ∈ (∅ : Finset (V × V)), A M e) ∩
      ⋂ k ∈ T, (⋂ e ∈ Dk k, A M e)ᶜ := by
    intro ω hω
    refine Set.mem_inter (by simp) ?_
    rw [Set.mem_iInter₂]
    intro k hk
    rw [Set.mem_compl_iff, ← hmutD k]
    exact hω.2 k.1 k.2 (Finset.mem_offDiag.1 hk).2.2
  refine (measure_mono hsub).trans ?_
  rw [hci, Finset.prod_empty, one_mul]
  have hcard : T.card = ℓ * (ℓ - 1) := by
    simp only [T, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_sub_one]
  rw [← hcard]
  apply Finset.prod_le_pow_card
  intro k _
  rw [← prod_axiom M _ (hDg k), ← hmutD k, hmeask]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ((q_ge M p hp0 hp1 hpmin
    (f k.1).1 (f k.2).2 (by rw [hqk]; exact h0)).trans_eq (hqk k.1 k.2))) _

def Good (ℓ : ℕ) (f : Fin ℓ → V × V) : Prop :=
  (∀ a b, (f a).1 = (f b).1 → a = b) ∧ (∀ a b, (f a).2 = (f b).2 → a = b) ∧
  (∀ a b, (f a).1 ≠ (f b).2) ∧
  (∀ a b, cls M (f a).1 = cls M (f b).1 ∧ cls M (f a).2 = cls M (f b).2)

theorem exists_good [Fintype Φ] (ℓ : ℕ) (ω : Ω)
    (F : IndependentOddCycleFamily (M.economyAt ω).graph)
    (hF : Fintype.card ((Φ × Bool) × (Φ × Bool)) * (ℓ - 1) < F.count) :
    ∃ f : Fin ℓ → V × V, Good M ℓ f ∧ ω ∈ Bset M ℓ f := by
  let i0 : ∀ a, Fin (F.cycle a).length := fun a => ⟨0, by have := (F.cycle a).length_ge_three; omega⟩
  let i1 : ∀ a, Fin (F.cycle a).length := fun a =>
    cyclicSucc (by have := (F.cycle a).length_ge_three; omega) (i0 a)
  have hi01 : ∀ a, i0 a ≠ i1 a := by
    intro a h
    have h3 := (F.cycle a).length_ge_three
    have := congrArg Fin.val h
    simp only [i0, i1, cyclicSucc, zero_add] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  let e : Fin F.count → V × V := fun a => ((F.cycle a).vertex (i0 a), (F.cycle a).vertex (i1 a))
  let τ : Fin F.count → (Φ × Bool) × (Φ × Bool) := fun a => (cls M (e a).1, cls M (e a).2)
  obtain ⟨y0, -, hy0⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin F.count))) (t := Finset.univ) (f := τ) (n := ℓ - 1)
    (fun _ _ => Finset.mem_univ _) (by simpa using hF)
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (s := {x ∈ Finset.univ | τ x = y0})
    (n := ℓ) (by omega)
  let σ := S.orderEmbOfFin hScard
  have hσS : ∀ a, σ a ∈ S := fun a => S.orderEmbOfFin_mem hScard a
  have hστ : ∀ a, τ (σ a) = y0 := fun a => (Finset.mem_filter.1 (hS (hσS a))).2
  have hσinj : ∀ a b, σ a = σ b → a = b := fun a b h => σ.injective h
  refine ⟨fun a => e (σ a), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b h
    by_contra hne
    exact F.globally_disjoint (σ a) (σ b) _ _ (fun h' => hne (hσinj a b h')) h
  · intro a b h
    by_contra hne
    exact F.globally_disjoint (σ a) (σ b) _ _ (fun h' => hne (hσinj a b h')) h
  · intro a b h
    by_cases hab : σ a = σ b
    · simp only [e] at h
      rw [hab] at h
      exact hi01 (σ b) ((F.cycle (σ b)).vertex_injective h)
    · exact F.globally_disjoint (σ a) (σ b) _ _ hab h
  · intro a b
    have ha := hστ a
    have hb := hστ b
    rw [← hb] at ha
    simp only [τ, Prod.mk.injEq] at ha
    exact ha
  · intro a
    exact (F.cycle (σ a)).compatible (i0 (σ a))
  · intro a b hab hm
    exact F.no_cross_edge (σ a) (σ b) (i0 (σ a)) (i1 (σ b)) (fun h => hab (hσinj a b h)) hm

theorem bad_bound [Fintype V] [Fintype Φ] [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure M.μ]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ν : Ω → ℕ)
    (hν : ∀ ω, IsIndependentOddCycleNumber (M.economyAt ω).graph (ν ω)) :
    M.μ {ω | Fintype.card ((Φ × Bool) × (Φ × Bool)) * (ℓ - 1) < ν ω} ≤
      ((Fintype.card V * Fintype.card V : ℕ) : ENNReal) ^ ℓ *
        (1 - ENNReal.ofReal (p ^ 2)) ^ (ℓ * (ℓ - 1)) := by
  have hsub : {ω | Fintype.card ((Φ × Bool) × (Φ × Bool)) * (ℓ - 1) < ν ω} ⊆
      ⋃ f ∈ (Finset.univ : Finset (Fin ℓ → V × V)).filter (Good M ℓ), Bset M ℓ f := by
    intro ω hω
    obtain ⟨F, hF⟩ := (hν ω).1
    obtain ⟨f, hf, hfB⟩ := exists_good M ℓ ω F (hF ▸ hω)
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩) hfB
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have a0 : Fin ℓ := ⟨0, by omega⟩
  calc ∑ f ∈ (Finset.univ : Finset (Fin ℓ → V × V)).filter (Good M ℓ), M.μ (Bset M ℓ f)
      ≤ ∑ f ∈ (Finset.univ : Finset (Fin ℓ → V × V)).filter (Good M ℓ),
          (1 - ENNReal.ofReal (p ^ 2)) ^ (ℓ * (ℓ - 1)) := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hf).2
        exact coll_bound M p hp0 hp1 hpmin ℓ f a0 h1 h2 h3 (fun a => h4 a a0)
    _ ≤ ∑ f : Fin ℓ → V × V, (1 - ENNReal.ofReal (p ^ 2)) ^ (ℓ * (ℓ - 1)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem nu_le_card [Fintype V] (ω : Ω) (ν : ℕ)
    (hν : IsIndependentOddCycleNumber (M.economyAt ω).graph ν) : ν ≤ Fintype.card V := by
  obtain ⟨F, rfl⟩ := hν.1
  let i0 : ∀ a, Fin (F.cycle a).length := fun a => ⟨0, by have := (F.cycle a).length_ge_three; omega⟩
  have hinj : Function.Injective fun a : Fin F.count => (F.cycle a).vertex (i0 a) := by
    intro a b h
    by_contra hne
    exact F.globally_disjoint a b _ _ hne h
  simpa using Fintype.card_le_of_injective _ hinj

end Model


theorem num_bound (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ)
    (hℓ : 5 * Real.log (n + 2) / p ^ 2 ≤ ((ℓ - 1 : ℕ) : ℝ)) :
    ((n * n : ℕ) : ℝ) ^ ℓ * (1 - p ^ 2) ^ (ℓ * (ℓ - 1)) ≤ ((n + 2 : ℝ)⁻¹) ^ 3 := by
  set L := Real.log (n + 2) with hL
  have hx : (0 : ℝ) < n + 2 := by positivity
  have hL0 : 0 < L := Real.log_pos (by have := n.cast_nonneg (α := ℝ); linarith)
  have hexpL : Real.exp L = n + 2 := Real.exp_log hx
  have hp2 : 0 < p ^ 2 := by positivity
  have hp21 : p ^ 2 ≤ 1 := by nlinarith
  -- first factor
  have h1 : ((n * n : ℕ) : ℝ) ^ ℓ ≤ Real.exp (2 * ℓ * L) := by
    have : ((n * n : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
      rw [show 2 * L = L + L by ring, Real.exp_add, hexpL]; push_cast
      nlinarith [n.cast_nonneg (α := ℝ)]
    calc ((n * n : ℕ) : ℝ) ^ ℓ ≤ Real.exp (2 * L) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) this ℓ
      _ = Real.exp (2 * ℓ * L) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (1 - p ^ 2) ^ (ℓ * (ℓ - 1)) ≤ Real.exp (-(p ^ 2 * (ℓ * (ℓ - 1 : ℕ) : ℝ))) := by
    have : 1 - p ^ 2 ≤ Real.exp (-p ^ 2) := by linarith [Real.add_one_le_exp (-p ^ 2)]
    calc (1 - p ^ 2) ^ (ℓ * (ℓ - 1)) ≤ Real.exp (-p ^ 2) ^ (ℓ * (ℓ - 1)) :=
          pow_le_pow_left₀ (by linarith) this _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hkey : p ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≥ 5 * L := by
    rw [div_le_iff₀ hp2] at hℓ; linarith
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have h3 : 2 * ℓ * L + -(p ^ 2 * (ℓ * (ℓ - 1 : ℕ) : ℝ)) ≤ -(3 * L) := by
    have : p ^ 2 * (ℓ * (ℓ - 1 : ℕ) : ℝ) = ℓ * (p ^ 2 * ((ℓ - 1 : ℕ) : ℝ)) := by ring
    rw [this]
    nlinarith
  calc ((n * n : ℕ) : ℝ) ^ ℓ * (1 - p ^ 2) ^ (ℓ * (ℓ - 1))
      ≤ Real.exp (2 * ℓ * L) * Real.exp (-(p ^ 2 * (ℓ * (ℓ - 1 : ℕ) : ℝ))) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = Real.exp (2 * ℓ * L + -(p ^ 2 * (ℓ * (ℓ - 1 : ℕ) : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(3 * L)) := Real.exp_le_exp.2 h3
    _ = ((n + 2 : ℝ)⁻¹) ^ 3 := by
        rw [Real.exp_neg, show 3 * L = (3 : ℕ) * L by norm_num, Real.exp_nat_mul, hexpL, inv_pow]

theorem main :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (ν : Ω → ℕ),
          M.HasParameters g p 2 →
          (∀ ω, IsIndependentOddCycleNumber (M.economyAt ω).graph (ν ω)) →
          Integrable (fun ω => (ν ω : ℝ)) M.μ →
          (∫ ω, (ν ω : ℝ) ∂M.μ) ≤ logarithmicBound C (Nat.card V) ∧
          M.μ {ω | (ν ω : ℝ) ≤ logarithmicBound C (Nat.card V)} ≥
            1 - thirdPowerTail (Nat.card V) := by
  intro g p hg hp0 hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set h : ℝ := (((2 * g) ^ 2 : ℕ) : ℝ) with hhdef
  have hh0 : 0 ≤ h := by positivity
  refine ⟨h * (5 / p ^ 2 + 1 / Real.log 2) + 1 / Real.log 2, by positivity, ?_⟩
  intro Org V Φ Ω _ _ _ _ _ _ M ν hpar hν _
  obtain ⟨hgΦ, -, -, -, hpmin, -⟩ := hpar
  haveI : Fintype Φ := Fintype.ofFinite Φ
  haveI : IsProbabilityMeasure M.μ := ⟨M.probability⟩
  have hn : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  set n := Nat.card V with hndef
  set L := Real.log (n + 2) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
  have hL0 : 0 < L := hlog2.trans_le hL2
  set c := ⌈5 * L / p ^ 2⌉₊ with hcdef
  set ℓ := c + 1 with hℓdef
  have hcardcls : Fintype.card ((Φ × Bool) × (Φ × Bool)) = (2 * g) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    rw [← Nat.card_eq_fintype_card, hgΦ]; ring
  have hBad := bad_bound M p hp0 hp1 hpmin ℓ (by omega) ν hν
  rw [hcardcls] at hBad
  set K : ℕ := (2 * g) ^ 2 * (ℓ - 1) with hKdef
  set Bad := {ω | K < ν ω} with hBaddef
  have hnum := num_bound n p hp0 hp1 ℓ (by omega) (by
    simp only [hℓdef, Nat.add_sub_cancel]; exact Nat.le_ceil _)
  have htail : thirdPowerTail n = ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 3) := by
    unfold thirdPowerTail
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 2
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hBad' : M.μ Bad ≤ ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 3) := by
    refine hBad.trans ?_
    have : ((Fintype.card V * Fintype.card V : ℕ) : ENNReal) ^ ℓ *
        (1 - ENNReal.ofReal (p ^ 2)) ^ (ℓ * (ℓ - 1)) =
        ENNReal.ofReal (((n * n : ℕ) : ℝ) ^ ℓ * (1 - p ^ 2) ^ (ℓ * (ℓ - 1))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (p := ((n * n : ℕ) : ℝ)) (by positivity),
        ENNReal.ofReal_pow (p := 1 - p ^ 2) (by linarith), ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast, hn]
    rw [this]; exact ENNReal.ofReal_le_ofReal hnum
  have hBadm : MeasurableSet Bad := (Set.toFinite _).measurableSet
  -- the threshold
  have hc : (c : ℝ) < 5 * L / p ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK : (K : ℝ) + 1 ≤ (h * (5 / p ^ 2 + 1 / Real.log 2) + 1 / Real.log 2) * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL2
    have hKr : (K : ℝ) = h * c := by
      simp only [hKdef, hhdef, hℓdef, Nat.add_sub_cancel]; push_cast; ring
    rw [hKr]
    have : (h * (5 / p ^ 2 + 1 / Real.log 2) + 1 / Real.log 2) * L =
        h * (5 * L / p ^ 2) + h * (L / Real.log 2) + L / Real.log 2 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hc.le hh0, mul_le_mul_of_nonneg_left h1 hh0]
  unfold logarithmicBound
  constructor
  · -- expectation
    have hpt : ∀ ω, (ν ω : ℝ) ≤ (K : ℝ) + n * Bad.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ Bad
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have := nu_le_card M ω (ν ω) (hν ω)
        rw [← hn] at this
        have : (ν ω : ℝ) ≤ n := by exact_mod_cast this
        linarith [K.cast_nonneg (α := ℝ)]
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        simp only [hBaddef, Set.mem_setOf_eq, not_lt] at hω
        exact_mod_cast hω
    have hint : ∫ ω, (ν ω : ℝ) ∂M.μ ≤ ∫ ω, ((K : ℝ) + n * Bad.indicator 1 ω) ∂M.μ :=
      integral_mono (Integrable.of_finite) (Integrable.of_finite) hpt
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
      integral_const_mul, integral_indicator_one hBadm] at hint
    simp only [probReal_univ, one_smul] at hint
    have hreal : M.μ.real Bad ≤ ((n + 2 : ℝ)⁻¹) ^ 3 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hBad'
    have hn1 : (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ 3 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ n + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      calc (n : ℝ) ≤ (n + 2) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (n + 2) ^ 3 := pow_le_pow_right₀ this (by norm_num)
    have : (n : ℝ) * M.μ.real Bad ≤ 1 :=
      (mul_le_mul_of_nonneg_left hreal (by positivity)).trans hn1
    linarith
  · -- probability
    have hsub : Badᶜ ⊆ {ω | (ν ω : ℝ) ≤ (h * (5 / p ^ 2 + 1 / Real.log 2) + 1 / Real.log 2) *
        Real.log (n + 2)} := by
      intro ω hω
      simp only [hBaddef, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hω ⊢
      have : (ν ω : ℝ) ≤ K := by exact_mod_cast hω
      linarith
    rw [ge_iff_le, htail]
    calc 1 - ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 3) ≤ 1 - M.μ Bad := tsub_le_tsub_left hBad' _
      _ = M.μ Badᶜ := (prob_compl_eq_one_sub hBadm).symm
      _ ≤ _ := measure_mono hsub

end KL4

end

theorem solution :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (ν : Ω → ℕ),
          M.HasParameters g p 2 →
          (∀ ω, IsIndependentOddCycleNumber (M.economyAt ω).graph (ν ω)) →
          Integrable (fun ω => (ν ω : ℝ)) M.μ →
          (∫ ω, (ν ω : ℝ) ∂M.μ) ≤ logarithmicBound C (Nat.card V) ∧
          M.μ {ω | (ν ω : ℝ) ≤ logarithmicBound C (Nat.card V)} ≥
            1 - thirdPowerTail (Nat.card V) :=
  KL4.main
