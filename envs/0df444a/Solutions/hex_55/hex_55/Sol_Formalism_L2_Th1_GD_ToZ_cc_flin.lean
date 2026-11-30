-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ToZ.cc_flin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:20.842435+00:00
-- url     : https://prove2.me/submissions/d7a344a7-58be-49d4-967d-b35098099d2a

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_41.hex_d6.Thm_Formalism_L2_Th1_GD_ToZ_cc_logForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G (linSub toZ phSum tens4 inBlock)
open Formalism.G (unitBall)
open Formalism.L2.Th1.GD.ToZ
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.ToZ
theorem _root_.solution {m : Type} [Fintype m] {l linv : PowerSeries K}
    (hl0 : PowerSeries.constantCoeff l = 0) (hv0 : PowerSeries.constantCoeff linv = 0) (c : m → K) :
    MvPowerSeries.constantCoeff
      (flin l linv c (fun w' => (MvPowerSeries.X w' : MvPowerSeries m K))) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (cc_logForm hl0 c) linv hv0
end Formalism.L2.Th1.GD.ToZ
