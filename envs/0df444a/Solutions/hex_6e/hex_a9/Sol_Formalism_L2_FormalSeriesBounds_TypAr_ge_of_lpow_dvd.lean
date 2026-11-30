-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.TypAr.ge_of_lpow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:19.198656+00:00
-- url     : https://prove2.me/submissions/af46f41a-6ff2-4611-9c4b-86d52c25b5ae

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Theorems.hex_bd.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_TypAr_ge_lpow
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_2a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ge_natCast
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast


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
open Formalism.L2.FormalSeriesBounds.TypAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.TypAr
theorem _root_.solution {k m : ℕ} (h : V.l ^ k ∣ m) : V.Ge (k : ℝ) (m : C) := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow]
  simpa using (ge_lpow (V := V) k).mul (VF.ge_natCast t)
end Formalism.L2.FormalSeriesBounds.TypAr
