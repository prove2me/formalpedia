-- Prove2me | solution 1 for N4Code.linear_opt_r0_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:52:26.666059+00:00
-- url     : https://prove2.me/submissions/1c0471a6-e81e-4df5-b658-a5f029d218ea

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
import Theorems.hex_f4.hex_1b.Thm_N4Code_r0_base_cases
import Theorems.hex_4d.hex_06.Thm_N4Code_r0_kkk_dominated
import Theorems.hex_6b.hex_b6.Thm_N4Code_r0_kkkm1m1_dominated
import Theorems.hex_ff.hex_69.Thm_N4Code_r0_ideals_equal
import Theorems.hex_11.hex_54.Thm_N4Code_linear_opt_engine
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1)) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) (linCode a b c hsum) →
      ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) (linCode a b c hsum) →
        UniversalStrictBetter (linCode (k + 1) (k + 1) (k - 2) (by omega)) (linCode a b c hsum) ∧
        UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) (linCode a b c hsum) := by
  let I1 : Code n := linCode (k + 1) (k + 1) (k - 2) (by omega)
  let I2 : Code n := linCode (k + 1) k (k - 1) (by omega)
  have hEqI : UniversalEqual I1 I2 := r0_ideals_equal hk hn (by omega) (by omega)
  have rbase : ∀ A B C : ℕ, ∀ hsumABC : A + B + C = n, C ≤ B → B ≤ A → A - C ≤ 3 →
      ¬ Equivalent I1 (linCode A B C hsumABC) → ¬ Equivalent I2 (linCode A B C hsumABC) →
        UniversalStrictBetter I1 (linCode A B C hsumABC) ∧
        UniversalStrictBetter I2 (linCode A B C hsumABC) := by
    intro A B C hsumABC hord1 hord2 hbase hne1 hne2
    rcases r0_base_cases hk ⟨hord1, hord2⟩ (by omega) hbase with hT | hT | hT | hT
    · rcases hT with ⟨hA, hB, hC⟩
      subst A
      subst B
      subst C
      have hdom2 : UniversalStrictBetter I2 (linCode k k k hsumABC) := by
        simpa [I2, linCode] using (r0_kkk_dominated hk hn hsumABC)
      exact ⟨universalStrictBetter_of_eq_right hEqI hdom2, hdom2⟩
    · rcases hT with ⟨hA, hB, hC⟩
      subst A
      subst B
      subst C
      have hEqI2 : Equivalent I2 (linCode (k + 1) k (k - 1) hsumABC) := by
        have hCastI2 : I2 = linCode (k + 1) k (k - 1) hsumABC := by
          dsimp [I2]
        rw [hCastI2]
        exact equivalent_refl _
      exact ⟨False.elim (hne2 hEqI2), False.elim (hne2 hEqI2)⟩
    · rcases hT with ⟨hA, hB, hC⟩
      subst A
      subst B
      subst C
      have hEqI1 : Equivalent I1 (linCode (k + 1) (k + 1) (k - 2) hsumABC) := by
        have hCastI1 : I1 = linCode (k + 1) (k + 1) (k - 2) hsumABC := by
          dsimp [I1]
        rw [hCastI1]
        exact equivalent_refl _
      exact ⟨False.elim (hne1 hEqI1), False.elim (hne1 hEqI1)⟩
    · rcases hT with ⟨hA, hB, hC⟩
      subst A
      subst B
      subst C
      have hdom2 : UniversalStrictBetter I2 (linCode (k + 2) (k - 1) (k - 1) hsumABC) := by
        simpa [I2, linCode] using (r0_kkkm1m1_dominated hk hn hsumABC)
      exact ⟨universalStrictBetter_of_eq_right hEqI hdom2, hdom2⟩
  intro a b c hsum hne1 hne2
  exact linear_opt_engine (I1 := I1) (I2 := I2) hEqI rbase a b c hsum hne1 hne2
end N4Code
