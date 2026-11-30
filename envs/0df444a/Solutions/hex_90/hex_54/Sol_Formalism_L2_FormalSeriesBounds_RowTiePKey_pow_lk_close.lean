-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.pow_lk_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:09.956493+00:00
-- url     : https://prove2.me/submissions/181ca56c-4b56-4e68-a308-88925247c505

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
import Theorems.hex_c1.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_pow_l_close
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKey
open RowTiePE0
section Val
variable {C : Type} [Field C] {V : VF C}
private lemma ge_zero_pow_of_ge_zero {s : C} (hs : V.Ge 0 s) (n : ℕ) : V.Ge 0 (s ^ n) := by
  unfold VF.Ge at hs ⊢
  rw [AddValuation.map_pow]
  have h0 : (0 : WithTop ℝ) ≤ V.v s := by simpa using hs
  simpa using nsmul_nonneg h0 n
end Val
section Main
end Main
end RowTiePKey
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution {s t : C} (hs : V.Ge 0 s) (ht : V.Ge 0 t) {r : ℝ} (hr : 0 ≤ r) (h : V.Ge r (s - t))
    (k : ℕ) (hk : 0 < k) : V.Ge (r + min 1 r) (s ^ V.l ^ k - t ^ V.l ^ k) := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [zero_add, pow_one]
      exact pow_l_close hs ht hr h
    · have h1 := ih hk'
      have hR : 0 ≤ r + min 1 r := add_nonneg hr (le_min zero_le_one hr)
      have h2 := pow_l_close (ge_zero_pow_of_ge_zero hs _) (ge_zero_pow_of_ge_zero ht _) hR h1
      rw [pow_succ, pow_mul, pow_mul]
      unfold VF.Ge at h2 ⊢
      refine le_trans ?_ h2
      exact_mod_cast le_add_of_nonneg_right (le_min zero_le_one hR)
end Formalism.L2.FormalSeriesBounds.RowTiePKey
