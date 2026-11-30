-- Prove2me | solution 1 for GlobalTheory.SgGrowth.isOpen_nbhdU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:40:33.723275+00:00
-- url     : https://prove2.me/submissions/0ce46711-8b5d-4c5c-a825-8fcf15dfd2e6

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
namespace GlobalTheory.SgGrowth
theorem _root_.solution : IsOpen (nbhdU k r) := by
  have : Continuous fun x : Mat k r => opn (x - 1) := continuous_opn.comp (continuous_id.sub continuous_const)
  exact isOpen_lt this continuous_const
end GlobalTheory.SgGrowth
