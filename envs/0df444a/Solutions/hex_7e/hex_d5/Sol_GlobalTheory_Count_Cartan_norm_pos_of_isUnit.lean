-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.norm_pos_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:50.63349+00:00
-- url     : https://prove2.me/submissions/8ba6ccd2-a0ca-427c-ba30-8a127b972afd

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution (hn : 1 ≤ n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) : 0 < ‖g‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact norm_pos_iff.mpr hg.ne_zero
end GlobalTheory.Count.Cartan
