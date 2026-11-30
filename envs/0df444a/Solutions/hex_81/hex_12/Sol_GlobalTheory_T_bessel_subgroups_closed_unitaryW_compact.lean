-- Prove2me | solution 1 for GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:26.67539+00:00
-- url     : https://prove2.me/submissions/86e25768-fb37-49e8-91bf-ebb2e9ff35d7

import Mathlib
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompact
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Theorems.hex_99.hex_d4.Thm_GlobalTheory_SgInf_closedSub_groups


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → 0 < Tz k r z → IsClosedSub k r (GG k r) ∧ IsClosedSub k r (Nset k r) ∧ IsClosedSub k r (UWset k r z) ∧ IsClosedSub k r (Sset k r z) ∧ IsCompact (UWset k r z) := by
  first | exact @GlobalTheory.SgInf.closedSub_groups | exact GlobalTheory.SgInf.closedSub_groups | (intros; apply GlobalTheory.SgInf.closedSub_groups <;> assumption)
end _root_.GlobalTheory.T
