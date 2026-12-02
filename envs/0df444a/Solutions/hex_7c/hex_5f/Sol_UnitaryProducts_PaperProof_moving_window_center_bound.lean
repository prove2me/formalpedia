-- Prove2me | solution 1 for UnitaryProducts.PaperProof.moving_window_center_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:23.126156+00:00
-- url     : https://prove2.me/submissions/9e84d44f-4e4c-4c2a-b67d-1785c8a70e02

module
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {θ a a₀ w : ℝ}
    (hθ : θ ∈ Icc a (a + w)) :
    |θ - (a₀ + w / 2)| ≤ |a - a₀| + w / 2 := by
  have hcenter : |θ - (a + w / 2)| ≤ w / 2 :=
    abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  calc
    _ = |(θ - (a + w / 2)) + (a - a₀)| := by congr 1; ring
    _ ≤ |θ - (a + w / 2)| + |a - a₀| := abs_add_le _ _
    _ ≤ |a - a₀| + w / 2 := by linarith
end UnitaryProducts.PaperProof
