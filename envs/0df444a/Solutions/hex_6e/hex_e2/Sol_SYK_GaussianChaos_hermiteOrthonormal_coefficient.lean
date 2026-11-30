-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteOrthonormal_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:20.228245+00:00
-- url     : https://prove2.me/submissions/a7f1df28-a56f-4bb7-b9ba-1ce237fdbca8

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
    (α : ι → ℕ) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ⟪hermiteOrthonormal α, f⟫_ℝ • hermiteOrthonormal α =
      (⟪hermiteLp α, f⟫_ℝ /
        ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α := by
  have hnorm : ‖hermiteLp α‖ ^ 2 =
      ∏ i : ι, ((α i).factorial : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_hermiteLp]
    simp
  have hpos := hermiteLp_norm_pos α
  simp only [hermiteOrthonormal, real_inner_smul_left, smul_smul]
  congr 1
  rw [← hnorm]
  field_simp
end SYK.GaussianChaos
