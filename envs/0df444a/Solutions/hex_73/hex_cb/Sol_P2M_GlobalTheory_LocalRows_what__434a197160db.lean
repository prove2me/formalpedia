-- Prove2me | solution 1 for P2M_GlobalTheory_LocalRows_what__434a197160db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:15:47.299662+00:00
-- url     : https://prove2.me/submissions/fe4067cb-825b-46c3-840d-063c17221706

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesOfSiegelWeil
import Definitions.hex_2a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsFinDimLink
import Definitions.hex_02.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeil
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtChoice
import Theorems.hex_67.hex_a3.Thm_GlobalTheory_LocalRows_at_choice
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.Cp
open GlobalTheory GlobalTheory.LocalRows
namespace GlobalTheory.LocalRows
theorem _root_.solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (Q : V4.Slot) (Lk : LkT Bundle), R1.LpSelectionAtBundlePoints Q Lk ∧ R1.IntegralSelectionAtBundlePoints Q Lk ∧ R1.TorsionFreenessAtBundlePoints Q Lk := fun hSW Q Lk =>
  ⟨Row.of_sel fun 𝒜 σ _ => (at_choice hSW 𝒜 σ).1, Row.of_sel fun 𝒜 σ _ => (at_choice hSW 𝒜 σ).2.1,
    Row.of_sel fun 𝒜 σ _ => (at_choice hSW 𝒜 σ).2.2⟩
end GlobalTheory.LocalRows
