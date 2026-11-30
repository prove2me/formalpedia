-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.units_of_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:09:48.837624+00:00
-- url     : https://prove2.me/submissions/3bacd4a3-1858-4324-a27b-eebb3c19c9e6

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_74.hex_1b.Thm_P2M_Formalism_L2_FormalSeriesBounds_IndAr_mm_add__cfa5dd660122
import Theorems.hex_15.hex_90.Thm_Formalism_L2_FormalSeriesBounds_IndAr_mm_of_ge
import Theorems.hex_9b.hex_08.Thm_Formalism_L2_FormalSeriesBounds_IndAr_mm_pow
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
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (x : O) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ b : ZMod d, V.Ge δ (em (b + 1) x - em b x ^ V.l)) (b1 b2 : ZMod d)
    (h12 : V.v (em b1 x - em b2 x) = 0) (b : ZMod d) : V.v (em b x) = 0 := by
  by_contra hne
  have h0 : V.Ge 0 (em b x) := hint b x
  have hpos : V.MM (em b x) := by
    unfold VF.MM
    unfold VF.Ge at h0
    exact lt_of_le_of_ne (by simpa using h0) (Ne.symm hne)
  have hall : ∀ s : ℕ, V.MM (em (b + s) x) := by
    intro s
    induction s with
    | zero => simpa using hpos
    | succ s ih =>
      have e : em (b + ((s + 1 : ℕ) : ZMod d)) x =
          (em (b + s + 1) x - em (b + s) x ^ V.l) + em (b + s) x ^ V.l := by
        rw [Nat.cast_succ, ← add_assoc]
        ring
      rw [e]
      exact mm_add' (mm_of_ge hδ0 (hδ (b + s))) (mm_pow ih (hint _ x) V.l_prime.ne_zero)
  have hany : ∀ c : ZMod d, V.MM (em c x) := by
    intro c
    have h1 := hall (c - b).val
    rw [ZMod.natCast_zmod_val] at h1
    simpa using h1
  have hdiff : V.MM (em b1 x - em b2 x) := by
    rw [sub_eq_add_neg]
    refine mm_add' (hany b1) ?_
    unfold VF.MM
    rw [AddValuation.map_neg]
    exact hany b2
  unfold VF.MM at hdiff
  rw [h12] at hdiff
  exact lt_irrefl _ hdiff
end Formalism.L2.FormalSeriesBounds.IndAr
