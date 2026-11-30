-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exp_truncEval_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:15:23.312883+00:00
-- url     : https://prove2.me/submissions/ce1246bd-9d69-4dca-b6df-4fcb54dadba1

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Theorems.hex_2f.hex_d0.Thm_GroundTheory_PAdicHodge_exp_subst_log
import Theorems.hex_3b.hex_54.Thm_GroundTheory_PAdicHodge_truncEval_subst
import Theorems.hex_d8.hex_cf.Thm_GroundTheory_PAdicHodge_truncEval_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {n : ℕ} {s : S} (hs : s ^ n = 0) :
    IsNilpotent.exp (truncEval s hs (log ℚ)) = 1 + s := by
  rw [← truncEval_exp (truncEval_pow_eq_zero hs constantCoeff_log),
    ← truncEval_subst hs (g := log ℚ) constantCoeff_log,
    exp_subst_log, map_add, map_one, truncEval_X]
end GroundTheory.PAdicHodge
