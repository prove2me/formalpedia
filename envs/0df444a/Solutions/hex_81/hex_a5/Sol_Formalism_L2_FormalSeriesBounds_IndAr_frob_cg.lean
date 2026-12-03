-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.frob_cg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:52.465616+00:00
-- url     : https://prove2.me/submissions/b4c420b3-7727-44d8-b599-7d9c27617ea3

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_88.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_refl
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_67.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_trans
import Theorems.hex_f5.hex_14.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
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
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_mul_lemma_2 {w w' : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w' b) : V.Ge (w + w') (a * b) := by
  unfold VF.Ge at *
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add ha hb
private theorem ge_one_lemma_5 : V.Ge 0 (1 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_one]
  simp
private theorem ge0_pow_lemma_8 {a : C} (ha : V.Ge 0 a) (n : ℕ) : V.Ge 0 (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ge_one_lemma_5
  | succ n ih =>
    rw [pow_succ]
    have h := ge_mul_lemma_2 ih ha
    rwa [add_zero] at h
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
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (x : O) {δ : ℝ}
    (hδ : ∀ b : ZMod d, V.Ge δ (em (b + 1) x - em b x ^ V.l)) (b : ZMod d) (s : ℕ) :
    Cg V δ (em b x ^ (V.l ^ s)) (em (b + s) x) := by
  induction s with
  | zero =>
    simp only [pow_zero, pow_one, Nat.cast_zero, add_zero]
    exact Cg.refl δ _
  | succ s ih =>
    have h1 : Cg V δ ((em b x ^ (V.l ^ s)) ^ V.l) (em (b + s) x ^ V.l) :=
      Cg.pow (ge0_pow_lemma_8 (hint b x) _) (hint _ x) ih V.l
    have h2 : Cg V δ (em (b + s) x ^ V.l) (em (b + s + 1) x) := Cg.symm (hδ (b + s))
    rw [pow_succ, pow_mul, Nat.cast_succ, ← add_assoc]
    exact h1.trans h2
end Formalism.L2.FormalSeriesBounds.IndAr
