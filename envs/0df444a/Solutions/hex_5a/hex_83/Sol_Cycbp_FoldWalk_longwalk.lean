-- Prove2me | solution 1 for Cycbp.FoldWalk.longwalk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:49:25.788235+00:00
-- url     : https://prove2.me/submissions/e7f80ab7-716f-4012-88c7-dc03b5e43116

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt
import Theorems.hex_d2.hex_e5.Thm_Cycbp_FoldWalk_long_chain
import Mathlib.Tactic.LinearCombination

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) {i : ℕ} (hi : 2 * k ^ 3 ≤ (k - 1) ^ (i - 1)) (hlong : (k - 1) ^ i < L + k ^ 3)
    (harm : 2 * ((c : ℤ) + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i)
    (harm' : 2 * ((L : ℤ) - c + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (k - 1) ^ (i - 1) := ⟨_, rfl⟩
  rw [← hB] at hi
  obtain ⟨t, ht⟩ : ∃ t, 2 * t + 4 = k := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 2, by omega⟩
  have hk3 : 16 * k ≤ k ^ 3 := by
    have : 16 ≤ k * k := Nat.mul_le_mul hk hk
    calc 16 * k ≤ (k * k) * k := Nat.mul_le_mul_right _ this
      _ = k ^ 3 := by ring
  -- `i ≥ 3`
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have : (k - 1) ^ (i - 1) ≤ (k - 1) ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← hB, pow_one] at this
    omega
  -- `B` is odd
  have hBodd : Odd B := by
    rw [hB]
    exact Odd.pow ⟨t + 1, by omega⟩
  obtain ⟨β, hβ⟩ := hBodd
  obtain ⟨h, hh⟩ : ∃ h, 2 * h + (k - 1) = B := ⟨β - (t + 1), by omega⟩
  obtain ⟨lam, hlam⟩ := hodd
  obtain ⟨d, hd⟩ : ∃ d, L = c + 1 + d := ⟨L - 1 - c, by omega⟩
  have hdL : L - 1 - c = d := by omega
  -- integer forms of the hypotheses
  have hBZ : ((k : ℤ) - 1) ^ (i - 1) = (B : ℤ) := by
    rw [hB]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    rfl
  have hpowZ : ((k : ℤ) - 1) ^ i = ((k : ℤ) - 1) * B := by
    rw [← hBZ, ← pow_succ']
    congr 1
    omega
  have hlongZ : ((k : ℤ) - 1) * B < L + (k : ℤ) ^ 3 := by
    rw [← hpowZ]
    have : (((k - 1) ^ i : ℕ) : ℤ) < ((L + k ^ 3 : ℕ) : ℤ) := by exact_mod_cast hlong
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
    exact this
  rw [hpowZ] at harm harm'
  have hiZ : 2 * (k : ℤ) ^ 3 ≤ B := by exact_mod_cast hi
  have hk3Z : 16 * (k : ℤ) ≤ (k : ℤ) ^ 3 := by exact_mod_cast hk3
  have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have htZ : 2 * (t : ℤ) + 4 = k := by exact_mod_cast ht
  have hhZ : 2 * (h : ℤ) + ((k : ℤ) - 1) = B := by
    have : ((2 * h + (k - 1) : ℕ) : ℤ) = (B : ℤ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
    exact this
  have hdZ : (L : ℤ) = c + 1 + d := by exact_mod_cast hd
  have hlamZ : (L : ℤ) = 2 * lam + 1 := by exact_mod_cast hlam
  have hβZ : (B : ℤ) = 2 * β + 1 := by exact_mod_cast hβ
  have hkB : (k : ℤ) * B = 2 * ((t : ℤ) * B) + 4 * B := by rw [← htZ]; ring
  have hK2 : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
  have hh1 : 1 ≤ h := by
    have : 32 * k ≤ B := by
      have := Nat.mul_le_mul_left 2 hk3
      omega
    omega
  -- the choice of `j0, j0'`
  obtain ⟨j0, j0', hj, hpar, hpar'⟩ : ∃ j0 j0' : ℕ,
      ((j0 = h ∧ j0' = h + (k - 2)) ∨ (j0 = h + (k - 1) ∧ j0' + 1 = h)) ∧
      (∃ m : ℤ, (c : ℤ) - j0 - (t + 1) = 2 * m) ∧ (∃ m : ℤ, (d : ℤ) - j0' - (t + 1) = 2 * m) := by
    rcases Int.even_or_odd ((c : ℤ) - h - (t + 1)) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨h, h + (k - 2), Or.inl ⟨rfl, rfl⟩, ⟨m, by linarith⟩, ⟨lam - m - h - 2 * t - 2, ?_⟩⟩
      push_cast [Nat.cast_sub (show 2 ≤ k by omega)]
      linarith
    · refine ⟨h + (k - 1), h - 1, Or.inr ⟨rfl, by omega⟩, ⟨m - t - 1, ?_⟩,
        ⟨lam - m - h - t - 1, ?_⟩⟩
      · push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
        linarith
      · push_cast [Nat.cast_sub hh1]
        linarith
  have hb1 : h ≤ j0 ∧ h ≤ j0' + 1 ∧ j0 + 1 ≤ h + k ∧ j0' + 1 ≤ h + k := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb1
  have hb1Z : (h : ℤ) ≤ j0 := by exact_mod_cast hb1
  have hb2Z : (h : ℤ) ≤ j0' + 1 := by exact_mod_cast hb2
  have hb3Z : (j0 : ℤ) + 1 ≤ h + k := by exact_mod_cast hb3
  have hb4Z : (j0' : ℤ) + 1 ≤ h + k := by exact_mod_cast hb4
  have hcZ : (c : ℤ) + 1 ≤ L := by exact_mod_cast hcL
  have hLZ : (L : ℤ) ≤ 2 * c + 1 := by exact_mod_cast hL
  have hjtZ : (j0 : ℤ) + t * B < d := by linarith
  have hjtZ' : (j0' : ℤ) + t * B < d := by linarith
  have hjt : j0 + t * B < L - 1 - c := by rw [hdL]; exact_mod_cast hjtZ
  have hjt' : j0' + t * B < L - 1 - c := by rw [hdL]; exact_mod_cast hjtZ'
  have hv : InSig k ((B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar
    apply inSig_of_even_gt hk heven
    · refine ⟨β - m + t * β, ?_⟩
      rw [hβZ]
      linear_combination -hm
    · linarith
  have hw : InSig k ((B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar'
    apply inSig_of_even_gt hk heven
    · refine ⟨β - m + t * β, ?_⟩
      rw [hβZ, hdZ]
      linear_combination -hm
    · linarith
  have hrv : 2 * (k - 1) ≤ c + 1 := by
    have : 32 * k ≤ B := by
      have := Nat.mul_le_mul_left 2 hk3
      omega
    omega
  have hrw : 2 * (k - 1) ≤ L - c := by
    have : 32 * k ≤ B := by
      have := Nat.mul_le_mul_left 2 hk3
      omega
    omega
  exact hf.long_chain hk heven hcL hL hne hi3 hB hh ht hj hjt hjt' hv hw hrv hrw
