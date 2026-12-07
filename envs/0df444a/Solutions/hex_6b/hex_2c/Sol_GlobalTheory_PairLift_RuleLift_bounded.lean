-- Prove2me | solution 1 for GlobalTheory.PairLift.RuleLift.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:43.500356+00:00
-- url     : https://prove2.me/submissions/b5df4cf5-dc1c-4bb4-a151-b12a19246328

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_46.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralForm
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_19.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroFockVacuumOfNonzeroThetaFunction
import Definitions.hex_1f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwiner
import Theorems.hex_ad.hex_02.Thm_GlobalTheory_Chain_CuspL2_bounded
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_CuspDecay_IsRapidDecay_bounded
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_03.hex_75.Thm_GlobalTheory_Grow_RapidDec_bounded
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_Grow_rapidDec_of_unifModGrowth
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid GlobalTheory.Chain.RealIt GlobalTheory.Chain.IoLift
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.PointAtPlaceHom
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.RuleLift
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
namespace GlobalTheory.PairLift.RuleLift
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (hθ : IsInfFam θ) {φ : GA D V → ℂ} (h : IsCuspGrow θ V φ) :
    ∃ B : ℝ, ∀ g, ‖φ g‖ ≤ B :=
  (GlobalTheory.Grow.rapidDec_of_unifModGrowth hP hθ h.1 h.2.1 h.2.2.2 h.2.2.1).bounded
end GlobalTheory.PairLift.RuleLift
