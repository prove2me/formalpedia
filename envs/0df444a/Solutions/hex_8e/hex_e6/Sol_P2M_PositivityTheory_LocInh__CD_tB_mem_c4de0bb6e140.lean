-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__CD_tB_mem_c4de0bb6e140
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:01:18.200486+00:00
-- url     : https://prove2.me/submissions/e6b3d9cf-6ed0-4857-8a13-5386a3e9799c

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_ed.hex_e2.Thm_P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103
import Theorems.hex_e1.hex_77.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_algebraMap_mem_fil_iff
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution : ιCD l (tB l) ∈ Per6.FilD l 1 := by
  rw [ιCD_tB]
  refine (IsPerfectoidField.algebraMap_mem_fil_iff (K := ℂ_[l]) (p := l) (tBdR l) 1).2 ?_
  rw [pow_one, maximalIdeal_eq_span_tBdR]
  exact Ideal.mem_span_singleton_self _
end PositivityTheory.LocInh
