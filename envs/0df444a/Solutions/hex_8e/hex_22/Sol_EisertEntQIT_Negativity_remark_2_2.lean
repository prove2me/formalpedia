-- Prove2me | solution 1 for EisertEntQIT.Negativity.remark_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:41:40.155977+00:00
-- url     : https://prove2.me/submissions/3f990765-bba0-4742-8042-87d7810c429f

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
import Definitions.hex_0f.hex_8f.Def_EisertEntQIT_Negativity_negativity

set_option autoImplicit false
open scoped ComplexOrder Matrix

theorem r22_quad (a b c : ℂ) (ha : a ≠ 0) : ∃ s : ℂ, a * s ^ 2 + b * s + c = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (discrim a b c)
  obtain ⟨s, hs⟩ := exists_quadratic_eq_zero ha ⟨z, hz⟩
  exact ⟨s, by rw [pow_two]; exact hs⟩

/-- A vector of `ℂ² ⊗ ℂ²` with zero determinant is a product vector. -/
theorem r22_prod (v : Fin 2 × Fin 2 → ℂ) (h : v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) = 0) :
    ∃ x y : Fin 2 → ℂ, ∀ a b, v (a, b) = x a * y b := by
  by_cases h0 : v (0, 0) = 0 ∧ v (0, 1) = 0
  · refine ⟨![0, 1], ![v (1, 0), v (1, 1)], fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h0.1, h0.2]
  · by_cases h1 : v (0, 0) = 0
    · have h2 : v (0, 1) ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
      have h3 : v (1, 0) = 0 := by
        rw [h1] at h
        have : v (0, 1) * v (1, 0) = 0 := by linear_combination -h
        exact (mul_eq_zero.1 this).resolve_left h2
      refine ⟨![1, v (1, 1) / v (0, 1)], ![0, v (0, 1)], fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h1, h3, h2]
    · refine ⟨![1, v (1, 0) / v (0, 0)], ![v (0, 0), v (0, 1)], fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h1]
      field_simp
      linear_combination h

/-- Every two-dimensional subspace of `ℂ² ⊗ ℂ²` contains a nonzero product vector. -/
theorem r22_span (v w : Fin 2 × Fin 2 → ℂ) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ x y : Fin 2 → ℂ, ∀ a b, s * v (a, b) + t * w (a, b) = x a * y b := by
  by_cases hv : v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) = 0
  · obtain ⟨x, y, h⟩ := r22_prod v hv
    exact ⟨1, 0, Or.inl one_ne_zero, x, y, fun a b => by rw [← h a b]; ring⟩
  · obtain ⟨s, hs⟩ := r22_quad _ (v (0, 0) * w (1, 1) + w (0, 0) * v (1, 1) -
      v (0, 1) * w (1, 0) - w (0, 1) * v (1, 0))
      (w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0)) hv
    obtain ⟨x, y, h⟩ := r22_prod (fun p => s * v p + 1 * w p) (by linear_combination hs)
    exact ⟨s, 1, Or.inr one_ne_zero, x, y, h⟩

open EisertEntQIT.Negativity in
theorem r22_form (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosSemidef)
    (x y : Fin 2 → ℂ) (p : Fin 2 × Fin 2 → ℂ) (hp : ∀ a b, p (a, b) = x a * y b) :
    0 ≤ star p ⬝ᵥ (partialTransposeB σ *ᵥ p) := by
  have h := hσ.dotProduct_mulVec_nonneg (fun q : Fin 2 × Fin 2 => x q.1 * star (y q.2))
  refine h.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    partialTransposeB, hp, star_mul', star_star]
  ring

open EisertEntQIT.Negativity in
theorem r22_two (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosSemidef)
    (hT : (partialTransposeB σ).IsHermitian) (i j : Fin 2 × Fin 2) (hij : i ≠ j) :
    0 ≤ hT.eigenvalues i ∨ 0 ≤ hT.eigenvalues j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hi, hj⟩ := hcon
  set v : Fin 2 × Fin 2 → ℂ := ⇑(hT.eigenvectorBasis i) with hv
  set w : Fin 2 × Fin 2 → ℂ := ⇑(hT.eigenvectorBasis j) with hw
  have ev : partialTransposeB σ *ᵥ v = hT.eigenvalues i • v := hT.mulVec_eigenvectorBasis i
  have ew : partialTransposeB σ *ᵥ w = hT.eigenvalues j • w := hT.mulVec_eigenvectorBasis j
  have inn : ∀ k l, star (⇑(hT.eigenvectorBasis k) : Fin 2 × Fin 2 → ℂ) ⬝ᵥ
      (⇑(hT.eigenvectorBasis l) : Fin 2 × Fin 2 → ℂ) = if k = l then 1 else 0 := by
    intro k l
    have := orthonormal_iff_ite.1 hT.eigenvectorBasis.orthonormal k l
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  obtain ⟨s, t, hst, x, y, hxy⟩ := r22_span v w
  have h := r22_form σ hσ x y (s • v + t • w) (fun a b => by
    rw [← hxy a b]; simp [smul_eq_mul])
  have e : star (s • v + t • w) ⬝ᵥ (partialTransposeB σ *ᵥ (s • v + t • w)) =
      ((Complex.normSq s * hT.eigenvalues i + Complex.normSq t * hT.eigenvalues j : ℝ) : ℂ) := by
    have i1 : star v ⬝ᵥ v = 1 := by rw [hv, inn, if_pos rfl]
    have i2 : star w ⬝ᵥ w = 1 := by rw [hw, inn, if_pos rfl]
    have i3 : star v ⬝ᵥ w = 0 := by rw [hv, hw, inn, if_neg hij]
    have i4 : star w ⬝ᵥ v = 0 := by rw [hv, hw, inn, if_neg hij.symm]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ev, ew]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, i1, i2, i3, i4, smul_eq_mul, Complex.real_smul]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  rw [e, Complex.zero_le_real] at h
  have n1 := Complex.normSq_nonneg s
  have n2 := Complex.normSq_nonneg t
  rcases hst with h1 | h1
  · have := Complex.normSq_pos.2 h1
    nlinarith
  · have := Complex.normSq_pos.2 h1
    nlinarith

open EisertEntQIT.Negativity in
theorem r22_tn {d : Type} [Fintype d] [DecidableEq d] (T : Matrix d d ℂ) (hT : T.IsHermitian) :
    traceNorm T = ∑ i, |hT.eigenvalues i| := by
  have hs : IsSelfAdjoint T := hT
  have h1 : cfc Real.sqrt (Tᴴ * T) = cfc (fun x : ℝ => |x|) T := by
    have e : Tᴴ * T = cfc (fun x : ℝ => x ^ 2) T := by
      rw [cfc_pow_id (R := ℝ) T 2, hT.eq, pow_two]
    rw [e, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) T]
    congr 1
    ext x
    exact Real.sqrt_sq_eq_abs x
  unfold traceNorm matAbs
  rw [h1, hT.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

theorem r22_four {n : ℕ} (hn : n = 4) (g : Fin n → ℝ) (hg : Antitone g) (hs : ∑ i, g i = 1)
    (h : ∀ i j, i ≠ j → 0 ≤ g i ∨ 0 ≤ g j) (h3 : 3 < n) :
    ∑ i, |g i| - 1 = 2 * max (-(g ⟨3, h3⟩)) 0 := by
  subst hn
  have h2 : 0 ≤ g 2 := by
    rcases h 2 3 (by decide) with h | h
    · exact h
    · exact h.trans (hg (by decide))
  have h1 : 0 ≤ g 1 := h2.trans (hg (by decide))
  have h0 : 0 ≤ g 0 := h1.trans (hg (by decide))
  rw [Fin.sum_univ_four] at hs ⊢
  rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
  change _ = 2 * max (-(g 3)) 0
  rcases le_total 0 (g 3) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; linarith
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]; linarith

open EisertEntQIT.Negativity in
theorem solution (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsState σ) :
    negativity σ =
      2 * max (-(partialTransposeB_isHermitian hσ.1.1).eigenvalues₀ ⟨3, by decide⟩) 0 := by
  have hT := partialTransposeB_isHermitian hσ.1.1
  let e : Fin (Fintype.card (Fin 2 × Fin 2)) ≃ Fin 2 × Fin 2 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ i, hT.eigenvalues i = hT.eigenvalues₀ (e.symm i) := fun i => rfl
  have hev' : ∀ i, hT.eigenvalues₀ i = hT.eigenvalues (e i) := fun i => by
    rw [hev, Equiv.symm_apply_apply]
  unfold negativity
  rw [r22_tn _ hT, ← e.sum_comp]
  simp only [← hev']
  refine r22_four (by decide) _ hT.eigenvalues₀_antitone ?_ ?_ _
  · simp only [hev']
    rw [e.sum_comp]
    have h1 := hT.trace_eq_sum_eigenvalues
    have h2 : (partialTransposeB σ).trace = 1 := by
      rw [← hσ.2]; rfl
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa using h3.symm
  · intro i j hij
    rw [hev', hev']
    exact r22_two σ hσ.1 hT _ _ (fun h => hij (e.injective h))
