-- Prove2me | solution 1 for IntersubjGPT.proposition_S_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:41.833357+00:00
-- url     : https://prove2.me/submissions/43a43bfb-e56c-48f6-8522-091d47f67b81

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT

section Simplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {v : Fin n → E}

private lemma s4_bary_exists {s : E} (hs : s ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = s := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hs
  obtain ⟨t, w, hw0, hw1, hwv⟩ := hs
  refine ⟨fun i => if i ∈ t then w i else 0, fun i => ?_, ?_, ?_⟩
  · show 0 ≤ (if i ∈ t then w i else 0)
    split_ifs with h
    · exact hw0 i h
    · exact le_refl 0
  · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
  · rw [← hwv, Finset.affineCombination_eq_linear_combination t v w hw1]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma s4_bary_unique (hv : AffineIndependent ℝ v) (w w' : Fin n → ℝ) (h1 : ∑ i, w i = 1)
    (h1' : ∑ i, w' i = 1) (h : ∑ i, w i • v i = ∑ i, w' i • v i) : w = w' := by
  refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv w w' h1 h1' ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    Finset.affineCombination_eq_linear_combination _ _ _ h1']
  exact h


private lemma s4_mem_hull {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (s : S) :
    (s : E) ∈ convexHull ℝ (Set.range v) := by rw [← hS]; exact s.2

/-- Barycentric coordinates of a point of the simplex. -/
private noncomputable def s4_bary {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (s : S) :
    Fin n → ℝ :=
  Classical.choose (s4_bary_exists (s4_mem_hull hS s))

private lemma s4_bary_spec {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (s : S) :
    (∀ i, 0 ≤ s4_bary hS s i) ∧ ∑ i, s4_bary hS s i = 1 ∧
      ∑ i, s4_bary hS s i • v i = (s : E) :=
  Classical.choose_spec (s4_bary_exists (s4_mem_hull hS s))

private lemma s4_bary_eq (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (s : S)
    (w : Fin n → ℝ) (h1 : ∑ i, w i = 1) (h : ∑ i, w i • v i = (s : E)) : s4_bary hS s = w :=
  s4_bary_unique hv _ _ (s4_bary_spec hS s).2.1 h1 ((s4_bary_spec hS s).2.2.trans h.symm)

private lemma s4_vertex_mem {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (j : Fin n) :
    v j ∈ S := by rw [hS]; exact subset_convexHull ℝ _ (Set.mem_range_self j)

private lemma s4_bary_vertex (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (j : Fin n) :
    s4_bary hS ⟨v j, s4_vertex_mem hS j⟩ = Pi.single j 1 := by
  refine s4_bary_eq hv hS _ _ (by simp) ?_
  simp [Pi.single_apply]

private lemma s4_bary_affine (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (s t r : S)
    (θ : ℝ) (hr : (r : E) = θ • (s : E) + (1 - θ) • (t : E)) :
    s4_bary hS r = θ • s4_bary hS s + (1 - θ) • s4_bary hS t := by
  refine s4_bary_eq hv hS r _ ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      (s4_bary_spec hS s).2.1, (s4_bary_spec hS t).2.1]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, (s4_bary_spec hS s).2.2, (s4_bary_spec hS t).2.2, hr]

/-- The affine function with prescribed vertex values. -/
private noncomputable def s4_mk {S : Set E} (hS : S = convexHull ℝ (Set.range v))
    (c : Fin n → ℝ) : S → ℝ :=
  fun s => ∑ i, s4_bary hS s i * c i

private lemma s4_mk_affine (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (c : Fin n → ℝ) :
    IsAffineOn S (s4_mk hS c) := by
  intro s t r θ _ _ hr
  simp only [s4_mk]
  rw [s4_bary_affine hv hS s t r θ hr]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]

private lemma s4_mk_vertex (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (c : Fin n → ℝ)
    (j : Fin n) : s4_mk hS c ⟨v j, s4_vertex_mem hS j⟩ = c j := by
  simp [s4_mk, s4_bary_vertex hv hS j, Pi.single_apply]

private lemma s4_mk_mem (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (c : Fin n → ℝ)
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1) : s4_mk hS c ∈ effects S := by
  refine ⟨s4_mk_affine hv hS c, fun s => ?_, fun s => ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg ((s4_bary_spec hS s).1 i) (hc0 i)
  · show ∑ i, s4_bary hS s i * c i ≤ 1
    calc ∑ i, s4_bary hS s i * c i ≤ ∑ i, s4_bary hS s i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc1 i) ((s4_bary_spec hS s).1 i)
      _ = 1 := by simp [(s4_bary_spec hS s).2.1]

/-- An affine function on the simplex which is nonnegative at the vertices is nonnegative. -/
private lemma s4_nonneg {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (f : S → ℝ)
    (hf : IsAffineOn S f) (hv0 : ∀ j, 0 ≤ f ⟨v j, s4_vertex_mem hS j⟩) : ∀ s, 0 ≤ f s := by
  have hconv : Convex ℝ S := by rw [hS]; exact convex_convexHull ℝ _
  let C : Set E := {e | ∃ h : e ∈ S, 0 ≤ f ⟨e, h⟩}
  have hC : Convex ℝ C := by
    rintro e₁ ⟨h₁, f₁⟩ e₂ ⟨h₂, f₂⟩ a b ha hb hab
    refine ⟨hconv h₁ h₂ ha hb hab, ?_⟩
    have hb' : b = 1 - a := by linarith
    rw [hf ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨a • e₁ + b • e₂, hconv h₁ h₂ ha hb hab⟩ a ha (by linarith)
      (by simp [hb'])]
    have : 0 ≤ 1 - a := by linarith
    positivity
  have hsub : Set.range v ⊆ C := by
    rintro _ ⟨j, rfl⟩
    exact ⟨s4_vertex_mem hS j, hv0 j⟩
  have hSC : S ⊆ C := by rw [hS]; exact convexHull_min hsub hC
  intro s
  obtain ⟨h, hs⟩ := hSC s.2
  exact hs

private lemma s4_eq {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (f g : S → ℝ)
    (hf : IsAffineOn S f) (hg : IsAffineOn S g)
    (hfg : ∀ j, f ⟨v j, s4_vertex_mem hS j⟩ = g ⟨v j, s4_vertex_mem hS j⟩) : f = g := by
  have hsub : ∀ (f g : S → ℝ), IsAffineOn S f → IsAffineOn S g → IsAffineOn S (f - g) := by
    intro f g hf hg s t r θ h0 h1 hr
    simp only [Pi.sub_apply]
    rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring
  funext s
  have h1 := s4_nonneg hS (f - g) (hsub f g hf hg) (fun j => by simp [hfg j]) s
  have h2 := s4_nonneg hS (g - f) (hsub g f hg hf) (fun j => by simp [hfg j]) s
  simp only [Pi.sub_apply] at h1 h2
  linarith

private lemma s4_vertex_extreme (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v)) (j : Fin n) :
    v j ∈ Set.extremePoints ℝ S := by
  refine ⟨s4_vertex_mem hS j, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
  set w₁ := s4_bary hS ⟨x₁, hx₁⟩
  set w₂ := s4_bary hS ⟨x₂, hx₂⟩
  have hs₁ := s4_bary_spec hS ⟨x₁, hx₁⟩
  have hs₂ := s4_bary_spec hS ⟨x₂, hx₂⟩
  have e1 : ∑ i, w₁ i • v i = x₁ := hs₁.2.2
  have e2 : ∑ i, w₂ i • v i = x₂ := hs₂.2.2
  have f1 : ∑ i, w₁ i = 1 := hs₁.2.1
  have f2 : ∑ i, w₂ i = 1 := hs₂.2.1
  have hcomb : a • w₁ + b • w₂ = Pi.single j 1 := by
    have h := s4_bary_vertex hv hS j
    rw [← h]
    symm
    refine s4_bary_eq hv hS _ _ ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, f1, f2]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        mul_smul]
      rw [← Finset.smul_sum, ← Finset.smul_sum, e1, e2]
      exact hx
  have hw₁ : w₁ = Pi.single j 1 := by
    have hzero : ∀ i, i ≠ j → w₁ i = 0 := by
      intro i hij
      have := congrFun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hij, if_false] at this
      have h1 := hs₁.1 i
      have h2 := hs₂.1 i
      nlinarith
    funext i
    by_cases hij : i = j
    · subst hij
      have hsum := hs₁.2.1
      rw [Finset.sum_eq_single i (fun k _ hk => hzero k hk) (by simp)] at hsum
      simp [hsum]
    · simp [Pi.single_apply, hij, hzero i hij]
  have := hs₁.2.2
  rw [show s4_bary hS ⟨x₁, hx₁⟩ = w₁ from rfl, hw₁] at this
  simp [Pi.single_apply] at this
  exact this.symm

end Simplex

/-- Couplings of a distribution with itself with minimal diagonal weight `max (2 p_max - 1) 0`. -/
private lemma s4_coupling {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x₀ : X) (hx₀ : ∀ x, p x ≤ p x₀) :
    ∃ q : X × X → ℝ, (∀ z, 0 ≤ q z) ∧ (∀ x, ∑ x', q (x, x') = p x) ∧
      (∀ x', ∑ x, q (x, x') = p x') ∧ ∑ x, q (x, x) = max (2 * p x₀ - 1) 0 := by
  have hcompl : ∑ x ∈ Finset.univ.erase x₀, p x = 1 - p x₀ := by
    rw [← hp1, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]; ring
  by_cases hhalf : 1 / 2 ≤ p x₀
  · let q : X × X → ℝ := fun z =>
      if z.1 = x₀ then (if z.2 = x₀ then 2 * p x₀ - 1 else p z.2)
      else (if z.2 = x₀ then p z.1 else 0)
    have hsymm : ∀ x x', q (x, x') = q (x', x) := by
      intro x x'
      simp only [q]
      by_cases h1 : x = x₀ <;> by_cases h2 : x' = x₀ <;> simp [h1, h2]
    have hrow : ∀ x, ∑ x', q (x, x') = p x := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have : ∀ x' ∈ Finset.univ.erase x, q (x, x') = p x' := by
          intro x' hx'
          have hne : x' ≠ x := Finset.ne_of_mem_erase hx'
          simp [q, hne]
        rw [Finset.sum_congr rfl this, hcompl]
        simp [q]; ring
      · simp only [q, hx, if_false]
        rw [Finset.sum_ite_eq']
        simp
    refine ⟨q, fun z => ?_, hrow, fun x' => ?_, ?_⟩
    · obtain ⟨x, x'⟩ := z
      simp only [q]
      split_ifs
      · linarith
      · exact hp0 _
      · exact hp0 _
      · exact le_refl 0
    · rw [← hrow x']
      exact Finset.sum_congr rfl fun x _ => hsymm x x'
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have : ∀ x ∈ Finset.univ.erase x₀, q (x, x) = 0 := by
        intro x hx
        have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
        simp [q, hne]
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, add_zero]
      simp only [q, if_true]
      rw [max_eq_left (by linarith)]
  · push_neg at hhalf
    have hlt : ∀ x, p x < 1 / 2 := fun x => lt_of_le_of_lt (hx₀ x) hhalf
    have hpos : ∀ x, 0 < 1 - 2 * p x := fun x => by linarith [hlt x]
    set K : ℝ := ∑ x, p x / (1 - 2 * p x) with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => div_nonneg (hp0 x) (hpos x).le
    have hK1 : (1 + K) ≠ 0 := by linarith
    let a : X → ℝ := fun x => 1 / ((1 + K) * (1 - 2 * p x))
    have ha0 : ∀ x, 0 < a x := fun x => by
      have := hpos x
      simp only [a]; positivity
    have haK : ∀ x, a x * (1 - 2 * p x) = 1 / (1 + K) := by
      intro x
      simp only [a]
      have := (hpos x).ne'
      field_simp
    have hT : ∑ x, p x * a x = K / (1 + K) := by
      have e : ∀ x, p x * a x = (p x / (1 - 2 * p x)) / (1 + K) := by
        intro x
        simp only [a]
        have := (hpos x).ne'
        field_simp
      rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, ← hK]
    let q : X × X → ℝ := fun z => if z.1 = z.2 then 0 else p z.1 * p z.2 * (a z.1 + a z.2)
    have hsymm : ∀ x x', q (x, x') = q (x', x) := by
      intro x x'
      simp only [q]
      by_cases h : x = x'
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    have hrow : ∀ x, ∑ x', q (x, x') = p x := by
      intro x
      have e : ∀ x', q (x, x') = p x * p x' * (a x + a x') -
          (if x = x' then p x * p x' * (a x + a x') else 0) := by
        intro x'
        simp only [q]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun x' _ => e x', Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      have e2 : ∑ x', p x * p x' * (a x + a x') = p x * (a x * ∑ x', p x' + ∑ x', p x' * a x') := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x' _ => ?_
        ring
      rw [e2, hp1, hT]
      have h1 := haK x
      have e3 : p x * (a x * 1 + K / (1 + K)) - p x * p x * (a x + a x) =
          p x * (a x * (1 - 2 * p x) + K / (1 + K)) := by ring
      rw [e3, h1]
      field_simp
    refine ⟨q, fun z => ?_, hrow, fun x' => ?_, ?_⟩
    · obtain ⟨x, x'⟩ := z
      simp only [q]
      split_ifs
      · exact le_refl 0
      · have := ha0 x; have := ha0 x'; have := hp0 x; have := hp0 x'; positivity
    · rw [← hrow x']
      exact Finset.sum_congr rfl fun x _ => hsymm x x'
    · simp only [q, if_true, Finset.sum_const_zero]
      rw [max_eq_right (by linarith)]

/-- (⇐): the vertex bound implies α-intersubjectivity. -/
private lemma s4_IS_of_bound {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {v : Fin n → E}
    (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v))
    {Y : Type*} [Fintype Y] (B : Y → S → ℝ) (hB : B ∈ Meas (effects S) 1 Y) (α : ℝ)
    (hb : ∀ s : S, (s : E) ∈ Set.extremePoints ℝ S → α ≤ max (2 * (⨆ y, B y s) - 1) 0) :
    IsAlphaIntersubjective (effects S) 1 α B := by
  classical
  intro D hD
  obtain ⟨⟨hDeff, _⟩, hrow, hcol⟩ := hD
  let g : S → ℝ := fun s => (∑ y, D (y, y)) s - α
  have hg : IsAffineOn S g := by
    intro s t r θ h0 h1 hr
    simp only [g, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun y _ => (hDeff (y, y)).1 s t r θ h0 h1 hr, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hvert : ∀ j, 0 ≤ g ⟨v j, s4_vertex_mem hS j⟩ := by
    intro j
    set s0 : S := ⟨v j, s4_vertex_mem hS j⟩
    have hb' := hb s0 (s4_vertex_extreme hv hS j)
    have hsum1 : ∑ y, B y s0 = 1 := by
      have := congrFun hB.2 s0
      simpa using this
    have hne : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hsum1
    obtain ⟨y₀, hy₀⟩ := exists_eq_ciSup_of_finite (f := fun y => B y s0)
    have hd0 : ∀ z, 0 ≤ D z s0 := fun z => (hDeff z).2.1 s0
    have hrow0 : ∑ y', D (y₀, y') s0 = B y₀ s0 := by
      have := congrFun (hrow y₀) s0
      simpa using this
    have hcol0 : ∀ y', ∑ y, D (y, y') s0 = B y' s0 := by
      intro y'
      have := congrFun (hcol y') s0
      simpa using this
    have hoff : ∑ y' ∈ Finset.univ.erase y₀, D (y₀, y') s0 ≤ 1 - B y₀ s0 := by
      calc ∑ y' ∈ Finset.univ.erase y₀, D (y₀, y') s0
          ≤ ∑ y' ∈ Finset.univ.erase y₀, B y' s0 := by
            refine Finset.sum_le_sum fun y' _ => ?_
            rw [← hcol0 y']
            exact Finset.single_le_sum (f := fun y => D (y, y') s0) (fun y _ => hd0 _)
              (Finset.mem_univ y₀)
        _ = 1 - B y₀ s0 := by
            rw [← hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]; ring
    have hdiag0 : 2 * B y₀ s0 - 1 ≤ D (y₀, y₀) s0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)] at hrow0
      linarith
    have htot : D (y₀, y₀) s0 ≤ ∑ y, D (y, y) s0 :=
      Finset.single_le_sum (f := fun y => D (y, y) s0) (fun y _ => hd0 _) (Finset.mem_univ y₀)
    have htot0 : 0 ≤ ∑ y, D (y, y) s0 := Finset.sum_nonneg fun y _ => hd0 _
    simp only [g, Finset.sum_apply]
    have hmax : max (2 * (⨆ y, B y s0) - 1) 0 ≤ ∑ y, D (y, y) s0 := by
      rw [← hy₀]
      exact max_le (by linarith) htot0
    linarith
  intro s
  have := s4_nonneg hS g hg hvert s
  simp only [g] at this
  show α * (1 : S → ℝ) s ≤ (∑ y, D (y, y)) s
  simp only [Pi.one_apply, mul_one]
  linarith

/-- (⇒): α-intersubjectivity implies the vertex bound. -/
private lemma s4_bound_of_IS {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {v : Fin n → E}
    (hv : AffineIndependent ℝ v) {S : Set E} (hS : S = convexHull ℝ (Set.range v))
    {Y : Type*} [Fintype Y] (B : Y → S → ℝ) (hB : B ∈ Meas (effects S) 1 Y) (α : ℝ)
    (hIS : IsAlphaIntersubjective (effects S) 1 α B) :
    ∀ s : S, (s : E) ∈ Set.extremePoints ℝ S → α ≤ max (2 * (⨆ y, B y s) - 1) 0 := by
  classical
  intro s hs
  have hs' : (s : E) ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by rw [← hS]; exact hs
  obtain ⟨k, hk⟩ := extremePoints_convexHull_subset hs'
  have hsk : s = ⟨v k, s4_vertex_mem hS k⟩ := Subtype.ext hk.symm
  subst hsk
  set s0 : S := ⟨v k, s4_vertex_mem hS k⟩
  let p : Fin n → Y → ℝ := fun j y => B y ⟨v j, s4_vertex_mem hS j⟩
  have hp0 : ∀ j y, 0 ≤ p j y := fun j y => (hB.1 y).2.1 _
  have hp1 : ∀ j y, p j y ≤ 1 := fun j y => (hB.1 y).2.2 _
  have hpsum : ∀ j, ∑ y, p j y = 1 := by
    intro j
    have := congrFun hB.2 ⟨v j, s4_vertex_mem hS j⟩
    simpa [p] using this
  have hne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hpsum k
    simp at this
  obtain ⟨y₀, hy₀⟩ := exists_eq_ciSup_of_finite (f := fun y => B y s0)
  have hy₀max : ∀ y, p k y ≤ p k y₀ := by
    intro y
    have : B y s0 ≤ ⨆ y, B y s0 :=
      le_ciSup (f := fun y => B y s0) (Set.finite_range _).bddAbove y
    simp only [p]
    rw [← hy₀] at this
    exact this
  obtain ⟨qk, hq0, hqrow, hqcol, hqdiag⟩ := s4_coupling (p k) (hp0 k) (hpsum k) y₀ hy₀max
  let Q : Fin n → Y × Y → ℝ := fun j z =>
    if j = k then qk z else (if z.1 = z.2 then p j z.1 else 0)
  have hQ0 : ∀ j z, 0 ≤ Q j z := by
    intro j z
    simp only [Q]
    split_ifs
    · exact hq0 z
    · exact hp0 j _
    · exact le_refl 0
  have hQrow : ∀ j y, ∑ y', Q j (y, y') = p j y := by
    intro j y
    simp only [Q]
    split_ifs with hj
    · subst hj; exact hqrow y
    · rw [Finset.sum_ite_eq]; simp
  have hQcol : ∀ j y', ∑ y, Q j (y, y') = p j y' := by
    intro j y'
    simp only [Q]
    split_ifs with hj
    · subst hj; exact hqcol y'
    · rw [Finset.sum_ite_eq']; simp
  have hQ1 : ∀ j z, Q j z ≤ 1 := by
    intro j z
    calc Q j z ≤ ∑ y', Q j (z.1, y') :=
          Finset.single_le_sum (f := fun y' => Q j (z.1, y')) (fun y' _ => hQ0 j _)
            (Finset.mem_univ z.2)
      _ = p j z.1 := hQrow j z.1
      _ ≤ 1 := hp1 j z.1
  let D : Y × Y → S → ℝ := fun z => s4_mk hS (fun j => Q j z)
  have hmk_sum : ∀ (F : Y → Y × Y) (s : S),
      ∑ y, D (F y) s = ∑ j, s4_bary hS s j * ∑ y, Q j (F y) := by
    intro F s
    simp only [D, s4_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hBval : ∀ y, B y = s4_mk hS (fun j => p j y) := by
    intro y
    refine s4_eq hS _ _ (hB.1 y).1 (s4_mk_affine hv hS _) fun j => ?_
    rw [s4_mk_vertex hv hS]
  have hD : D ∈ JM (effects S) 1 B B := by
    refine ⟨⟨fun z => s4_mk_mem hv hS _ (fun j => hQ0 j z) (fun j => hQ1 j z), ?_⟩, ?_, ?_⟩
    · funext s
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      simp only [D, s4_mk]
      rw [Finset.sum_comm]
      have : ∀ y, ∑ y', ∑ j, s4_bary hS s j * Q j (y, y') =
          ∑ j, s4_bary hS s j * p j y := by
        intro y
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hQrow]
      simp only [Pi.one_apply]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
      simp only [← Finset.mul_sum, hpsum, mul_one]
      exact (s4_bary_spec hS s).2.1
    · intro y
      funext s
      rw [Finset.sum_apply, hmk_sum (fun y' => (y, y')) s, hBval y]
      simp only [s4_mk]
      exact Finset.sum_congr rfl fun j _ => by rw [hQrow]
    · intro y'
      funext s
      rw [Finset.sum_apply, hmk_sum (fun y => (y, y')) s, hBval y']
      simp only [s4_mk]
      exact Finset.sum_congr rfl fun j _ => by rw [hQcol]
  have h := hIS D hD s0
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply] at h
  have hval : ∀ y, D (y, y) s0 = qk (y, y) := by
    intro y
    simp only [D]
    rw [s4_mk_vertex hv hS]
    simp [Q]
  rw [Finset.sum_congr rfl fun y _ => hval y, hqdiag] at h
  rw [← hy₀]
  exact h

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    (hcl : IsClassical Sys.S) {X : Type*} [Fintype X] (A : X → Sys.S → ℝ)
    (hA : A ∈ Meas (effects Sys.S) 1 X) (α : ℝ) :
    (IsAlphaIntersubjective (effects Sys.S) 1 α A ↔
        ∀ s : Sys.S, (s : E) ∈ Set.extremePoints ℝ Sys.S →
          α ≤ max (2 * (⨆ x, A x s) - 1) 0) ∧
      (IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α A ↔
        ∀ s : Sys.S, (s : E) ∈ Set.extremePoints ℝ Sys.S →
          α ≤ max (2 * (⨆ x, A x s) - 1) 0) := by
  classical
  obtain ⟨n, v, hv, hS⟩ := hcl
  refine ⟨⟨s4_bound_of_IS hv hS A hA α, s4_IS_of_bound hv hS A hA α⟩, ⟨fun hCIS => ?_, fun hb => ?_⟩⟩
  · -- reindex `A` by `Fin m`
    let e := Fintype.equivFin X
    let B : Fin (Fintype.card X) → Sys.S → ℝ := fun y => A (e.symm y)
    have hBmeas : B ∈ Meas (effects Sys.S) 1 (Fin (Fintype.card X)) := by
      refine ⟨fun y => hA.1 _, ?_⟩
      rw [← hA.2]
      exact Equiv.sum_comp e.symm A
    have hcg : IsCoarseGraining A B := by
      refine ⟨e, fun y => ?_⟩
      have : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact Equiv.apply_eq_iff_eq_symm_apply e
      rw [this, Finset.sum_singleton]
    have hISB := hCIS (Fin (Fintype.card X)) B hBmeas hcg
    intro s hs
    have := s4_bound_of_IS hv hS B hBmeas α hISB s hs
    have hsup : (⨆ y, B y s) = ⨆ x, A x s := Equiv.iSup_comp (g := fun x => A x s) e.symm
    rwa [hsup] at this
  · intro Y _ _ B hB hcg
    obtain ⟨π, hπ⟩ := hcg
    refine s4_IS_of_bound hv hS B hB α fun s hs => ?_
    have h := hb s hs
    -- the maximal outcome of `B` dominates the maximal outcome of `A`
    by_cases hX : Nonempty X
    · obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite (f := fun x => A x s)
      have hle : A x₀ s ≤ B (π x₀) s := by
        rw [← hπ (π x₀), Finset.sum_apply]
        exact Finset.single_le_sum (f := fun x => A x s) (fun x _ => (hA.1 x).2.1 s)
          (by simp)
      have hle2 : B (π x₀) s ≤ ⨆ y, B y s :=
        le_ciSup (f := fun y => B y s) (Set.finite_range _).bddAbove (π x₀)
      have : (⨆ x, A x s) ≤ ⨆ y, B y s := by rw [← hx₀]; linarith
      calc α ≤ max (2 * (⨆ x, A x s) - 1) 0 := h
        _ ≤ max (2 * (⨆ y, B y s) - 1) 0 := max_le_max (by linarith) le_rfl
    · rw [not_nonempty_iff] at hX
      have := congrFun hA.2 s
      simp at this
