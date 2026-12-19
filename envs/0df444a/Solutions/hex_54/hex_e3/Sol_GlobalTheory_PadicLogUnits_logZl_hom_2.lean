-- Prove2me | solution 2 for GlobalTheory.PadicLogUnits.logZl_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T06:31:01.702768+00:00
-- url     : https://prove2.me/submissions/c99f7594-741c-4c1a-98b2-5af57e22ed7d

import Mathlib
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Theorems.hex_a8.hex_33.Thm_GlobalTheory_PadicLogUnits_norm_lg
import Theorems.hex_fc.hex_fe.Thm_GlobalTheory_PadicLogUnits_lg_mul
import Theorems.hex_ab.hex_5d.Thm_GlobalTheory_PadicLogUnits_lg_pow
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_PadicLogUnits_continuousOn_lg
import Theorems.hex_f5.hex_32.Thm_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one
import Theorems.hex_25.hex_f0.Thm_GlobalTheory_PadicLogUnits_zpow_le_third
import Theorems.hex_9b.hex_2a.Thm_P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5
import Theorems.hex_cb.hex_c1.Thm_GlobalTheory_PadicLogUnits_logZl_eq
import Theorems.hex_6c.hex_e6.Thm_GlobalTheory_PadicLogUnits_norm_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : ∀ (l : Nat) [Fact l.Prime],
    (∀ u w : (_root_.Padic l), (_root_.Norm.norm (u)) = 1 → (_root_.Norm.norm (w)) = 1 →
      Formalism.MainNotions.LocalSituation.logZl l (u * w) = Formalism.MainNotions.LocalSituation.logZl l u + Formalism.MainNotions.LocalSituation.logZl l w) ∧
    ContinuousOn (Formalism.MainNotions.LocalSituation.logZl l) (fun u => (_root_.Norm.norm (u)) = 1) ∧
    (∀ u : (_root_.Padic l), (_root_.Norm.norm (u)) = 1 → (_root_.Norm.norm (Formalism.MainNotions.LocalSituation.logZl l u)) ≤ 1) ∧
    ∀ j : Nat, 1 ≤ j → (l = 2 → 2 ≤ j) → ∀ u : (_root_.Padic l), (_root_.Norm.norm (u - 1)) ≤ (l : Real) ^ (-(j : Int)) →
      (_root_.Norm.norm (Formalism.MainNotions.LocalSituation.logZl l u)) = (_root_.Norm.norm (u - 1)) := by
  intro l hl
  refine ⟨fun u w hu hw => ?_, ?_, fun u hu => ?_, fun j h1 h2 u hu => ?_⟩
  · rw [_root_.GlobalTheory.PadicLogUnits.logZl_eq, _root_.GlobalTheory.PadicLogUnits.logZl_eq, _root_.GlobalTheory.PadicLogUnits.logZl_eq, mul_pow,
      _root_.GlobalTheory.PadicLogUnits.lg_mul (_root_.GlobalTheory.PadicLogUnits.norm_unit_pow_sub_one' hu) (_root_.GlobalTheory.PadicLogUnits.norm_unit_pow_sub_one' hw), add_div]
  · exact (_root_.GlobalTheory.PadicLogUnits.continuousOn_lg.comp (continuous_pow (l * (l - 1))).continuousOn
      fun u hu => _root_.GlobalTheory.PadicLogUnits.norm_unit_pow_sub_one' hu).div_const _
  · have hl1 : (1 : Real) ≤ l := by exact_mod_cast hl.out.one_le
    rw [_root_.GlobalTheory.PadicLogUnits.logZl_eq, norm_div, _root_.GlobalTheory.PadicLogUnits.norm_lg (_root_.GlobalTheory.PadicLogUnits.norm_unit_pow_sub_one' hu), norm_mul, _root_.GlobalTheory.PadicLogUnits.norm_sub_one,
      mul_one, Padic.norm_p, div_le_one (by positivity)]
    refine (_root_.GlobalTheory.PadicLogUnits.norm_unit_pow_sub_one hu).trans ?_
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hl1 (by norm_num)
  · have hu' := hu.trans (_root_.GlobalTheory.PadicLogUnits.zpow_le_third h1 h2)
    have h0 : (l : (_root_.Padic l)) ≠ 0 := by exact_mod_cast hl.out.ne_zero
    have h3 : (l : (_root_.Padic l)) - 1 ≠ 0 := by
      rw [← norm_ne_zero_iff, _root_.GlobalTheory.PadicLogUnits.norm_sub_one]; exact one_ne_zero
    rw [_root_.GlobalTheory.PadicLogUnits.logZl_eq, (_root_.GlobalTheory.PadicLogUnits.lg_pow hu' _).2, Nat.cast_mul, Nat.cast_sub hl.out.one_le, Nat.cast_one,
      mul_div_cancel_left₀ _ (mul_ne_zero h0 h3), _root_.GlobalTheory.PadicLogUnits.norm_lg hu']
