-- Prove2me | solution 1 for im_inner_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:54.395897+00:00
-- url     : https://prove2.me/submissions/e27ce904-49fc-4ff1-a597-517311a7aabe

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ F) (W : F →L[ℂ] F)
    (lam : Fin n → ℝ) (he : ∀ k, W (e k) = exp (lam k * I) • e k) (y : F) :
    (⟪y, W y⟫_ℂ).im = ∑ k, Real.sin (lam k) * ‖⟪e k, y⟫_ℂ‖ ^ 2 := by
  have h1 : ∀ k, ⟪e k, W y⟫_ℂ = exp (lam k * I) * ⟪e k, y⟫_ℂ := by
    intro k
    conv_lhs => rw [← e.sum_repr' y]
    simp only [map_sum, map_smul, he, smul_smul, inner_sum, inner_smul_right,
      OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  rw [← e.sum_inner_mul_inner y (W y), Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1]
  have hz : ⟪y, e k⟫_ℂ = (starRingEnd ℂ) ⟪e k, y⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hz]
  have : (starRingEnd ℂ) ⟪e k, y⟫_ℂ * (exp (lam k * I) * ⟪e k, y⟫_ℂ) =
      exp (lam k * I) * ((‖⟪e k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [this, Complex.im_mul_ofReal, exp_ofReal_mul_I_im]
