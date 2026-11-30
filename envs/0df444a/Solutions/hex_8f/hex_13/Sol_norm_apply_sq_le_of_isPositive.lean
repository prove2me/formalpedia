-- Prove2me | solution 1 for norm_apply_sq_le_of_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:59.775364+00:00
-- url     : https://prove2.me/submissions/9ac38770-480c-4817-9072-36ce31f3e010

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {A : E →L[ℂ] E} (hA : A.IsPositive) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖A‖ * RCLike.re ⟪x, A x⟫_ℂ := by
  have h0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).2 hA
  set S := CFC.sqrt A
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A h0
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSS : ‖S‖ ^ 2 = ‖A‖ := by
    rw [← hS, sq]
    have := CStarRing.norm_star_mul_self (x := S)
    rw [hSsa.star_eq] at this
    rw [this]
  have h1 : ‖S x‖ ^ 2 = RCLike.re ⟪x, A x⟫_ℂ := by
    rw [← hS, ContinuousLinearMap.mul_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hSsa.star_eq]
    rw [@norm_sq_eq_re_inner ℂ]
  calc ‖A x‖ ^ 2 = ‖S (S x)‖ ^ 2 := by rw [← hS]; rfl
    _ ≤ (‖S‖ * ‖S x‖) ^ 2 := by gcongr; exact S.le_opNorm _
    _ = ‖A‖ * RCLike.re ⟪x, A x⟫_ℂ := by rw [mul_pow, hSS, h1]
