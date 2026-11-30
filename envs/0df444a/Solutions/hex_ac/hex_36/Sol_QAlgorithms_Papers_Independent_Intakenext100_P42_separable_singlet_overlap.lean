-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P42.separable_singlet_overlap
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:08:42.716313+00:00
-- url     : https://prove2.me/submissions/06b51172-cf7b-4db2-ac6c-3c1efae702e9

import Definitions.hex_2e.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P42
import Mathlib.Tactic

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder ENNReal Topology

namespace QAlgorithms.Papers.Independent.Intakenext100.P42

open QAlgorithms QAlgorithms.Entanglement

open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

open QAlgorithms.Papers.Independent.Information100.P04 (copies)

open QAlgorithms.Papers.Independent.Bridge50.P49 (groupedProduct)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.31,38: JOINT overlap of m Bell pairs with a state separable across the
full Alice:Bob cut, rather than a product of marginal overlap estimates. -/
theorem _root_.solution (m : ℕ)
    (rho : Matrix (Qubits m × Qubits m) (Qubits m × Qubits m) ℂ)
    (hrho : IsSeparableDensity rho) :
    effectProb (pureDensity (maxEntangled m)) rho ≤ 1 / (2 : ℝ)^m  := by
  obtain ⟨n, w, A, B, hw, hws, hd, rfl⟩ := hrho
  have minor : ∀ (M : Matrix (Qubits m) (Qubits m) ℂ), M.PosSemidef → ∀ x y,
      ‖M x y‖^2 ≤ (M x x).re * (M y y).re := by
    intro M hM x y
    have h2 := (hM.submatrix ![x,y]).det_nonneg
    rw [Matrix.det_fin_two] at h2
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have hh : M y x = star (M x y) := (hM.isHermitian.apply y x).symm
    have rx : (M x x).im = 0 := by
      have := congrArg Complex.im (hM.isHermitian.apply x x)
      simp at this; linarith
    have ry : (M y y).im = 0 := by
      have := congrArg Complex.im (hM.isHermitian.apply y y)
      simp at this; linarith
    rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
    have := (Complex.le_def.mp h2).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, rx, ry, Complex.ofReal_re] at this
    push_cast at this
    linarith
  have diag : ∀ (M : Matrix (Qubits m) (Qubits m) ℂ), M.PosSemidef → ∀ x, 0 ≤ (M x x).re := by
    intro M hM x
    have := hM.diag_nonneg (i := x)
    exact (Complex.le_def.mp this).1
  have bound : ∀ j, ∑ x, ∑ y, ‖A j x y‖ * ‖B j x y‖ ≤ 1 := by
    intro j
    obtain ⟨⟨ha, ta⟩, ⟨hb, tb⟩⟩ := hd j
    have sa : ∑ x, (A j x x).re = 1 := by
      have := congrArg Complex.re ta
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    have sb : ∑ x, (B j x x).re = 1 := by
      have := congrArg Complex.re tb
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    set f : Qubits m → ℝ := fun x => Real.sqrt ((A j x x).re * (B j x x).re) with hf
    have h1 : ∀ x y, ‖A j x y‖ * ‖B j x y‖ ≤ f x * f y := by
      intro x y
      have u := Real.le_sqrt_of_sq_le (minor _ ha x y)
      have v := Real.le_sqrt_of_sq_le (minor _ hb x y)
      have := mul_le_mul u v (norm_nonneg _) (Real.sqrt_nonneg _)
      refine this.trans (le_of_eq ?_)
      simp only [hf]
      rw [← Real.sqrt_mul (mul_nonneg (diag _ ha x) (diag _ ha y)),
        ← Real.sqrt_mul (mul_nonneg (diag _ ha x) (diag _ hb x))]
      congr 1; ring
    have h2 : (∑ x, f x)^2 ≤ (∑ x, (A j x x).re) * (∑ x, (B j x x).re) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => diag _ ha x) (fun x _ => diag _ hb x)
        (fun x _ => le_of_eq (Real.sq_sqrt (mul_nonneg (diag _ ha x) (diag _ hb x))))
    rw [sa, sb, mul_one] at h2
    calc ∑ x, ∑ y, ‖A j x y‖ * ‖B j x y‖ ≤ ∑ x, ∑ y, f x * f y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
      _ = (∑ x, f x)^2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ 1 := h2
  set c : ℝ := (Real.sqrt ((2 : ℝ) ^ m))⁻¹ with hc
  have hc2 : c^2 = 1/(2:ℝ)^m := by
    rw [hc, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have term : ∀ j, (pureDensity (maxEntangled m) * Matrix.kronecker (A j) (B j)).trace
      = ((c^2 : ℝ) : ℂ) * ∑ x, ∑ y, A j x y * B j x y := by
    intro j
    have eψ : ∀ p : Qubits m × Qubits m, maxEntangled m p = if p.1 = p.2 then (c:ℂ) else 0 := by
      intro p; simp [maxEntangled, hc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QAlgorithms.pureDensity, Matrix.of_apply, eψ]
    simp only [Fintype.sum_prod_type, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal, ite_mul, mul_ite, zero_mul, mul_zero, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  unfold QAlgorithms.effectProb
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have : ∀ j, ((pureDensity (maxEntangled m) * ((w j : ℂ) • Matrix.kronecker (A j) (B j))).trace).re
      ≤ w j * (1/(2:ℝ)^m) := by
    intro j
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, term, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hc2]
    apply mul_le_mul_of_nonneg_left _ (hw j)
    have : (∑ x, ∑ y, A j x y * B j x y).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      refine le_trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _) ?_
      simp only [norm_mul]; exact bound j
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1/(2:ℝ)^m by positivity)
    simpa using this
  refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hws, one_mul]


end QAlgorithms.Papers.Independent.Intakenext100.P42

end

