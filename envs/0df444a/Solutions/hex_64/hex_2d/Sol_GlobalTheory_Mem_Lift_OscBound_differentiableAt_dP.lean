-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.differentiableAt_dP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:00:27.17834+00:00
-- url     : https://prove2.me/submissions/2bdad70c-08f7-45a8-a386-37c44bbfee39

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_74.hex_91.Thm_GlobalTheory_Mem_Lift_OscBound_differentiableAt_det
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_Mem_Lift_OscBound_detPlus_sandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (s A A' : Matrix ι ι ℂ) {M : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (hX : ∀ i j, HasDerivAt (fun t => M t i j) (X i j) 0) :
    DifferentiableAt ℝ (fun t => dP s (A * M t * A')) 0 := by
  have hX' : HasDerivAt (fun t => (Matrix.of.symm (M t) : ι → ι → ℂ)) (Matrix.of.symm X) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hX i j
  simp only [detPlus_sandwich]
  exact differentiableAt_det
    (((ContinuousLinearMap.differentiableAt _).comp (0 : ℝ) hX'.differentiableAt).add_const _)
end GlobalTheory.Mem.Lift.OscBound
