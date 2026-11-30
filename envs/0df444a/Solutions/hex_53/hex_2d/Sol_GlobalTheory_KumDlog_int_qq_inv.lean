-- Prove2me | solution 1 for GlobalTheory.KumDlog.int_qq_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:56.57431+00:00
-- url     : https://prove2.me/submissions/60ca3e90-0c85-4194-b58a-d72e25d124b7

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Theorems.hex_69.hex_51.Thm_GlobalTheory_KumDlog_int_alg
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_ea.hex_7f.Thm_GlobalTheory_KumDlog_int_of_pow
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KumDlog_ppow_pos
import Theorems.hex_43.hex_f4.Thm_GlobalTheory_KumDlog_kummerTower_qq_pow_level_eq_q
import Theorems.hex_46.hex_37.Thm_GlobalTheory_KumDlog_isUnit_qO
import Theorems.hex_fe.hex_d1.Thm_GlobalTheory_K5_Basic_isUnit_qO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution (T : Tower p Ω) (n : ℕ) : IsInt p (T.qq n)⁻¹ := by
  refine int_of_pow (ppow_pos (p := p) n) ?_
  obtain ⟨w, hw⟩ := (isUnit_qO (p := p))
  rw [inv_pow, kummerTower_qq_pow_level_eq_q, ← hw]
  refine int_congr (int_alg (↑w⁻¹ : O0 p)) ?_
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; simp)
end GlobalTheory.KumDlog
