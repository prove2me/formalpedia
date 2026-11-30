-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.mm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:44.2905+00:00
-- url     : https://prove2.me/submissions/cfe52c08-ee36-4cd4-8a9d-132d9e1b85c8

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_5d.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IndAr_mm_mul_int
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {a : C} (ha : V.MM a) (hi : V.Ge 0 a) {n : ℕ} (hn : n ≠ 0) : V.MM (a ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction m with
  | zero => simpa using ha
  | succ m ih =>
    rw [pow_succ]
    exact mm_mul_int (ih (Nat.succ_ne_zero _)) hi
end Formalism.L2.FormalSeriesBounds.IndAr
