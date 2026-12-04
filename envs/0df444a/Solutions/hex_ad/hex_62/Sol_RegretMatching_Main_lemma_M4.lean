-- Prove2me | solution 1 for RegretMatching.Main.lemma_M4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:26:26.817946+00:00
-- url     : https://prove2.me/submissions/2ff428aa-c892-4946-bfd2-ec9cc9d7b98f

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace RM4Aux

open RegretMatching.Main

lemma bound01 {B : Type} [Fintype B] (κ : (n : ℕ) → (Fin n → B) → B → ℝ)
    (hnn : ∀ n, 1 ≤ n → ∀ b b', 0 ≤ κ n b b') (hs : ∀ n, 1 ≤ n → ∀ b, ∑ b', κ n b b' = 1) :
    ∀ w n, 1 ≤ n → ∀ (b : Fin n → B) (b' : B),
      0 ≤ multiStep κ n b w b' ∧ multiStep κ n b w b' ≤ 1 := by
  intro w
  induction w with
  | zero =>
    intro n hn b b'
    refine ⟨hnn n hn b b', ?_⟩
    show κ n b b' ≤ 1
    rw [← hs n hn b]
    exact Finset.single_le_sum (fun x _ => hnn n hn b x) (Finset.mem_univ b')
  | succ w ih =>
    intro n hn b b'
    show 0 ≤ ∑ bn : B, κ n b bn * multiStep κ (n + 1) (Fin.snoc b bn) w b' ∧
      ∑ bn : B, κ n b bn * multiStep κ (n + 1) (Fin.snoc b bn) w b' ≤ 1
    constructor
    · exact Finset.sum_nonneg fun bn _ => mul_nonneg (hnn n hn b bn) (ih (n + 1) (by omega) _ b').1
    · calc ∑ bn : B, κ n b bn * multiStep κ (n + 1) (Fin.snoc b bn) w b'
          ≤ ∑ bn : B, κ n b bn * 1 :=
            Finset.sum_le_sum fun bn _ =>
              mul_le_mul_of_nonneg_left (ih (n + 1) (by omega) _ b').2 (hnn n hn b bn)
        _ = 1 := by simp [hs n hn b]

end RM4Aux

open RegretMatching.Main

theorem solution
    {B : Type} [Fintype B] (κX κY : (n : ℕ) → (Fin n → B) → B → ℝ)
    (hX_nonneg : ∀ n, 1 ≤ n → ∀ b b', 0 ≤ κX n b b')
    (hX_sum : ∀ n, 1 ≤ n → ∀ b, ∑ b', κX n b b' = 1)
    (hY_nonneg : ∀ n, 1 ≤ n → ∀ b b', 0 ≤ κY n b b')
    (hY_sum : ∀ n, 1 ≤ n → ∀ b, ∑ b', κY n b b' = 1)
    (β : ℕ → ℝ) (hβ : ∀ n, 1 ≤ n → ∀ b b', |κX n b b' - κY n b b'| ≤ β n) :
    ∀ n, 1 ≤ n → ∀ (w : ℕ) (b : Fin n → B) (b' : B),
      |multiStep κX n b w b' - multiStep κY n b w b'|
        ≤ (Fintype.card B : ℝ) * ∑ r ∈ Finset.range (w + 1), β (n + r) := by
  intro n hn w
  induction w generalizing n with
  | zero =>
    intro b b'
    show |κX n b b' - κY n b b'| ≤ (Fintype.card B : ℝ) * ∑ r ∈ Finset.range (0 + 1), β (n + r)
    have h := hβ n hn b b'
    have hβ0 : 0 ≤ β n := le_trans (abs_nonneg _) h
    have hcard : (1 : ℝ) ≤ Fintype.card B := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨b'⟩
    simp only [zero_add, Finset.sum_range_one, add_zero]
    nlinarith
  | succ w ih =>
    intro b b'
    show |∑ bn : B, κX n b bn * multiStep κX (n + 1) (Fin.snoc b bn) w b' -
        ∑ bn : B, κY n b bn * multiStep κY (n + 1) (Fin.snoc b bn) w b'| ≤ _
    have hsplit : ∑ bn : B, κX n b bn * multiStep κX (n + 1) (Fin.snoc b bn) w b' -
        ∑ bn : B, κY n b bn * multiStep κY (n + 1) (Fin.snoc b bn) w b'
        = ∑ bn : B, (κX n b bn - κY n b bn) * multiStep κX (n + 1) (Fin.snoc b bn) w b' +
          ∑ bn : B, κY n b bn * (multiStep κX (n + 1) (Fin.snoc b bn) w b' -
            multiStep κY (n + 1) (Fin.snoc b bn) w b') := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro bn _; ring
    rw [hsplit]
    set T := ∑ r ∈ Finset.range (w + 1), β (n + 1 + r) with hT
    have h1 : |∑ bn : B, (κX n b bn - κY n b bn) * multiStep κX (n + 1) (Fin.snoc b bn) w b'|
        ≤ (Fintype.card B : ℝ) * β n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ bn : B, |(κX n b bn - κY n b bn) * multiStep κX (n + 1) (Fin.snoc b bn) w b'|
          ≤ ∑ _bn : B, β n := by
            apply Finset.sum_le_sum; intro bn _
            rw [abs_mul]
            have hb := RM4Aux.bound01 κX hX_nonneg hX_sum w (n + 1) (by omega) (Fin.snoc b bn) b'
            have hm : |multiStep κX (n + 1) (Fin.snoc b bn) w b'| ≤ 1 := by
              rw [abs_of_nonneg hb.1]; exact hb.2
            have hk := hβ n hn b bn
            calc |κX n b bn - κY n b bn| * |multiStep κX (n + 1) (Fin.snoc b bn) w b'|
                ≤ β n * 1 := mul_le_mul hk hm (abs_nonneg _) (le_trans (abs_nonneg _) hk)
              _ = β n := mul_one _
        _ = (Fintype.card B : ℝ) * β n := by simp
    have h2 : |∑ bn : B, κY n b bn * (multiStep κX (n + 1) (Fin.snoc b bn) w b' -
            multiStep κY (n + 1) (Fin.snoc b bn) w b')| ≤ (Fintype.card B : ℝ) * T := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ bn : B, |κY n b bn * (multiStep κX (n + 1) (Fin.snoc b bn) w b' -
              multiStep κY (n + 1) (Fin.snoc b bn) w b')|
          ≤ ∑ bn : B, κY n b bn * ((Fintype.card B : ℝ) * T) := by
            apply Finset.sum_le_sum; intro bn _
            rw [abs_mul, abs_of_nonneg (hY_nonneg n hn b bn)]
            apply mul_le_mul_of_nonneg_left _ (hY_nonneg n hn b bn)
            exact ih (n + 1) (by omega) (Fin.snoc b bn) b'
        _ = (Fintype.card B : ℝ) * T := by rw [← Finset.sum_mul, hY_sum n hn b, one_mul]
    have hsum : ∑ r ∈ Finset.range (w + 1 + 1), β (n + r) = β n + T := by
      rw [Finset.sum_range_succ', hT, add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro r _; congr 1; omega
    rw [hsum]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (Fintype.card B : ℝ) * β n + (Fintype.card B : ℝ) * T := add_le_add h1 h2
      _ = _ := by ring
