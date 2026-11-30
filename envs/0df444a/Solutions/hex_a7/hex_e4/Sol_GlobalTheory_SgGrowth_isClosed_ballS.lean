-- Prove2me | solution 1 for GlobalTheory.SgGrowth.isClosed_ballS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:56.100224+00:00
-- url     : https://prove2.me/submissions/8e7ca945-504a-4986-8459-c0cd66db4d31

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_ff.hex_34.Thm_GlobalTheory_SgGrowth_continuous_opn
import Theorems.hex_97.hex_56.Thm_GlobalTheory_SgInf_OpNormU_continuous_opn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
attribute [local instance] isAddHaarMeasure_volume_Mt
namespace GlobalTheory.SgGrowth
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) (R : ℝ) : IsClosed (ballS S R) :=
  hS.2.1.inter (isClosed_le continuous_opn continuous_const)
end GlobalTheory.SgGrowth
