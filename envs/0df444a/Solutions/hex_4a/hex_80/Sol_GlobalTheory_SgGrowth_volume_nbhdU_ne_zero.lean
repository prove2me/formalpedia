-- Prove2me | solution 1 for GlobalTheory.SgGrowth.volume_nbhdU_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:27.159387+00:00
-- url     : https://prove2.me/submissions/ef9ecb5e-1cac-4bc5-8bb3-3a3c3363ca8c

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_d9.hex_dc.Thm_P2M_GlobalTheory_SgGrowth_opn_zero__54d733ede87c
import Theorems.hex_46.hex_17.Thm_GlobalTheory_SgGrowth_isOpen_nbhdU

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
theorem _root_.solution : volume (nbhdU k r) ≠ 0 := by
  refine isOpen_nbhdU.measure_ne_zero volume ⟨(1 : Mat k r), ?_⟩
  show opn ((1 : Mat k r) - 1) < 1 / 4
  rw [sub_self, opn_zero']
  norm_num
end GlobalTheory.SgGrowth
