-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.IndAr.ge_l_pow_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:01.382261+00:00
-- url     : https://prove2.me/submissions/8fb5cc31-f552-4170-b455-1e9fd5fdf2b0

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cd.hex_66.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_pow_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_mono_lemma_3 {w w' : ℝ} {a : C} (ha : V.Ge w a) (h : w' ≤ w) : V.Ge w' a :=
  le_trans (WithTop.coe_le_coe.2 h) ha
private theorem ge_l_lemma_9 : V.Ge 1 (V.l : C) := by
  unfold VF.Ge
  rw [V.v_l]
  simp
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution : V.Ge 1 ((V.l : C) ^ d) := by
  have h := ge_pow_mul (ge_l_lemma_9 (V := V)) d
  apply ge_mono_lemma_3 h
  have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  linarith
end Formalism.L2.FormalSeriesBounds.IndAr
