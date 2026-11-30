-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.omJ_kM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:55.923887+00:00
-- url     : https://prove2.me/submissions/ef55a6f6-c66a-484e-a48e-a0b80d6ef95f

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_43.hex_b6.Thm_GlobalTheory_Mem_Lift_OscBound_crd_kM
import Theorems.hex_1d.hex_a3.Thm_GlobalTheory_RealWeil_UnitaryOsc_omJ_cplx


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
theorem _root_.solution {s : Matrix ι ι ℂ} (hs1 : sᴴ = s) (hs2 : s * s = 1) {G : Type} [Group G] (m : G →* Matrix ι ι ℂ)
    (hms : ∀ g, (m g)ᴴ * s * m g = s) (g : G) (x y : EuclideanSpace ℂ ι) :
    omJ (cplx s hs1 hs2) (kM m g x) (kM m g y) = omJ (cplx s hs1 hs2) x y := by
  rw [omJ_cplx, omJ_cplx, crd_kM, crd_kM, form_mulVec, hms]
end GlobalTheory.Mem.Lift.OscBound
