-- Prove2me | solution 1 for SYK.GaussianChaos.hasSum_hermiteCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:46.203792+00:00
-- url     : https://prove2.me/submissions/4e6ddab5-019d-49d6-bc16-c61b7044da3d

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_f7.hex_ed.Thm_SYK_GaussianChaos_hasSum_hermiteOrthonormal
public import Theorems.hex_6e.hex_e2.Thm_SYK_GaussianChaos_hermiteOrthonormal_coefficient

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (hdense : (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤)
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun α : ι → ℕ =>
      (⟪hermiteLp α, f⟫_ℝ /
        ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α) f := by
  simpa only [← hermiteOrthonormal_coefficient] using hasSum_hermiteOrthonormal hdense f
end SYK.GaussianChaos
