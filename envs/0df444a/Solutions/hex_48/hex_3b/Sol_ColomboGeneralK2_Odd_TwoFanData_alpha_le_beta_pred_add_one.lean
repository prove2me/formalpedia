-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.alpha_le_beta_pred_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:16.409433+00:00
-- url     : https://prove2.me/submissions/368a24b5-d723-48f3-8b62-c5dc9a716fe8

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Theorems.hex_9b.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_lt_beta


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
namespace TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m)
    (a : Nat) (ha : 0 < a) (ham : a < m) :
    (D.alpha ⟨a, ham⟩ : Nat) ≤
      (D.beta ⟨a - 1, by omega⟩ : Nat) + 1 := by
  by_contra hnot
  have hgap : (D.beta ⟨a - 1, by omega⟩ : Nat) + 1 <
      (D.alpha ⟨a, ham⟩ : Nat) := by omega
  let p : Fin (2 * m) :=
    ⟨(D.beta ⟨a - 1, by omega⟩ : Nat) + 1, by
      have halpha := (D.alpha ⟨a, ham⟩).isLt
      omega⟩
  obtain ⟨q, hq⟩ := D.merge.rank.surjective p
  rcases q with q | q
  · by_cases hqa : (q : Nat) < a
    · have hqpred : q ≤ ⟨a - 1, by omega⟩ := by
        apply Fin.le_iff_val_le_val.mpr
        change (q : Nat) ≤ a - 1
        omega
      have hleft := D.alpha_strictMono.monotone hqpred
      have hpair := D.alpha_lt_beta ⟨a - 1, by omega⟩
      have hlt : (D.alpha q : Nat) < (p : Nat) := by
        change (D.alpha q : Nat) <
          (D.beta ⟨a - 1, by omega⟩ : Nat) + 1
        exact lt_of_le_of_lt hleft (by omega)
      have heq : D.alpha q = p := hq
      apply (ne_of_lt (show D.alpha q < p by exact hlt))
      exact heq
    · have haq : (⟨a, ham⟩ : Fin m) ≤ q := by
        apply Fin.le_iff_val_le_val.mpr
        change a ≤ (q : Nat)
        omega
      have hleft := D.alpha_strictMono.monotone haq
      have heq : D.alpha q = p := hq
      rw [heq] at hleft
      exact (not_lt_of_ge hleft)
        (show p < D.alpha ⟨a, ham⟩ by exact hgap)
  · by_cases hqa : (q : Nat) < a
    · have hqpred : q ≤ ⟨a - 1, by omega⟩ := by
        apply Fin.le_iff_val_le_val.mpr
        change (q : Nat) ≤ a - 1
        omega
      have hright := D.beta_strictMono.monotone hqpred
      have heq : D.beta q = p := hq
      rw [heq] at hright
      change (D.beta ⟨a - 1, by omega⟩ : Nat) + 1 ≤
        (D.beta ⟨a - 1, by omega⟩ : Nat) at hright
      omega
    · have haq : (⟨a, ham⟩ : Fin m) ≤ q := by
        apply Fin.le_iff_val_le_val.mpr
        change a ≤ (q : Nat)
        omega
      have hleft := D.alpha_strictMono.monotone haq
      have hpair := D.alpha_lt_beta q
      have heq : D.beta q = p := hq
      rw [heq] at hpair
      have : (D.alpha ⟨a, ham⟩ : Nat) < (p : Nat) :=
        lt_of_le_of_lt hleft hpair
      exact (not_lt_of_ge hgap.le) this
end TwoFanData
end ColomboGeneralK2.Odd
