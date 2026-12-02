-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.GmExArith.lim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:09.822141+00:00
-- url     : https://prove2.me/submissions/710aa1b7-af72-4b9c-8647-d6d4436f664f

import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Theorems.hex_ec.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_tele
import Theorems.hex_4f.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_Kf_spec
import Theorems.hex_a9.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_Kf_mono
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.GmExArith
open Formalism.L2.FormalSeriesBounds NumberField
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.GmExArith
theorem _root_.solution (z : ℕ → C) {ε : ℝ} (hC : Cpl V) (hε : 0 < ε)
    (h : ∀ k : ℕ, V.Ge ((k + 1 : ℝ) * ε) (z (k + 1) - z k)) :
    ∃ t, ∀ n : ℕ, V.Ge n (t - z (Kf ε n)) := by
  refine hC (fun n => z (Kf ε n)) fun n => ?_
  refine (tele z hε.le h _ _ (Kf_mono hε (Nat.le_succ n))).mono ?_
  have := Kf_spec hε n
  rw [add_mul, one_mul]
  linarith
end Formalism.L2.FormalSeriesBounds.GmExArith
