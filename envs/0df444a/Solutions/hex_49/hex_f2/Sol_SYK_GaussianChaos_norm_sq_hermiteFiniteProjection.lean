-- Prove2me | solution 1 for SYK.GaussianChaos.norm_sq_hermiteFiniteProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:24.488661+00:00
-- url     : https://prove2.me/submissions/3cb2fd50-97ac-4452-8dc8-3f6b6ea42b64

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ‖hermiteFiniteProjection s f‖ ^ 2 =
      ∑ α ∈ s, |⟪hermiteLp α, f⟫_ℝ| ^ 2 /
        ∏ i : ι, ((α i).factorial : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simp only [hermiteFiniteProjection, inner_sum, sum_inner,
    real_inner_smul_left, inner_smul_right, inner_hermiteLp]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' s α, if_pos hα]
  have hfac : (∏ i : ι, ((α i).factorial : ℝ)) ≠ 0 :=
    ne_of_gt (hermiteFactorial_pos α)
  rw [sq_abs]
  field_simp
end SYK.GaussianChaos
