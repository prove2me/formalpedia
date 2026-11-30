-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.coeff_mul_qj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:59:41.269531+00:00
-- url     : https://prove2.me/submissions/ab814db8-37eb-4e5a-8a97-4e5f6abe24be

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (x : Lau p) (j r : ℤ) : (x * HahnSeries.single j (1 : ℤ_[p])).coeff r = x.coeff (r - j) := by
  have : r = (r - j) + j := by ring
  conv_lhs => rw [this]
  rw [HahnSeries.coeff_mul_single_add, mul_one]
end GlobalTheory.K5.QRoot
