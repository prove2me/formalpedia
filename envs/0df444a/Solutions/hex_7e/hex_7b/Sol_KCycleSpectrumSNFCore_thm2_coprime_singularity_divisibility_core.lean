-- Prove2me | solution 1 for KCycleSpectrumSNFCore.thm2_coprime_singularity_divisibility_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:51:25.518661+00:00
-- url     : https://prove2.me/submissions/b6a4e384-ad69-4688-848c-cc840b58b4ca

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R
import Theorems.hex_da.hex_18.Thm_KCycleSpectrumSNFCore_coprime_k_succ_mul
import Theorems.hex_24.hex_41.Thm_KCycleSpectrumSNFCore_coprime_mul_dvd_of_dvd

open KCycleSpectrumSNFCore

theorem solution (n k D : Nat) :
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let B := (D - 1) * k + 1
    let g_B := Nat.gcd n B
    (Nat.gcd k B = 1) ∧
    (g_k ∣ g_A) ∧
    (Nat.gcd g_k g_B = 1) ∧
    (g_k > 0 → (g_A / g_k) ∣ D) ∧
    (B ≤ n → g_B ∣ (n - B)) ∧
    (Nat.gcd g_A g_B = 1 → g_A * g_B ∣ n) := by
  intro g_k g_A B g_B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coprime_k_succ_mul k (D - 1)
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left n k
    · exact Nat.dvd_trans (Nat.gcd_dvd_right n k) (Nat.dvd_mul_left k D)
  · have hd1 : Nat.gcd g_k g_B ∣ k := Nat.dvd_trans (Nat.gcd_dvd_left g_k g_B) (Nat.gcd_dvd_right n k)
    have hd2 : Nat.gcd g_k g_B ∣ B := Nat.dvd_trans (Nat.gcd_dvd_right g_k g_B) (Nat.gcd_dvd_right n B)
    have hd3 : Nat.gcd g_k g_B ∣ Nat.gcd k B := Nat.dvd_gcd hd1 hd2
    rw [coprime_k_succ_mul k (D - 1)] at hd3
    exact Nat.eq_one_of_dvd_one hd3
  · intro hgk_pos
    -- Prove q := g_A / g_k divides D constructively via gcd_mul_left!
    have hgk_dvd_gA : g_k ∣ g_A :=
      Nat.dvd_gcd (Nat.gcd_dvd_left n k) (Nat.dvd_trans (Nat.gcd_dvd_right n k) (Nat.dvd_mul_left k D))
    have hq_mul : g_k * (g_A / g_k) = g_A := Nat.mul_div_cancel' hgk_dvd_gA
    have hq_dvd_n_div : g_A / g_k ∣ n / g_k := by
      have h1 : g_k * (g_A / g_k) ∣ g_k * (n / g_k) := by
        rw [hq_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
        exact Nat.gcd_dvd_left n (D * k)
      exact (Nat.mul_dvd_mul_iff_left hgk_pos).mp h1
    have hq_dvd_Dk_div : g_A / g_k ∣ D * (k / g_k) := by
      have h1 : g_k * (g_A / g_k) ∣ g_k * (D * (k / g_k)) := by
        rw [hq_mul]
        have heq : g_k * (D * (k / g_k)) = D * k := by
          calc g_k * (D * (k / g_k)) = D * (g_k * (k / g_k)) := Nat.mul_left_comm g_k D (k / g_k)
            _ = D * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)]
        rw [heq]
        exact Nat.gcd_dvd_right n (D * k)
      exact (Nat.mul_dvd_mul_iff_left hgk_pos).mp h1
    have hcop_nk : Nat.gcd (n / g_k) (k / g_k) = 1 := by
      have hmul : g_k * Nat.gcd (n / g_k) (k / g_k) = g_k * 1 := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left n k),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right n k), Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hgk_pos hmul
    have h1 : g_A / g_k ∣ D * (n / g_k) := Nat.dvd_trans hq_dvd_n_div (Nat.dvd_mul_left (n / g_k) D)
    have hg : g_A / g_k ∣ Nat.gcd (D * (n / g_k)) (D * (k / g_k)) := Nat.dvd_gcd h1 hq_dvd_Dk_div
    rw [Nat.gcd_mul_left D (n / g_k) (k / g_k), hcop_nk, Nat.mul_one] at hg
    exact hg
  · intro _
    exact Nat.dvd_sub (Nat.gcd_dvd_left n B) (Nat.gcd_dvd_right n B)
  · intro hcop
    exact coprime_mul_dvd_of_dvd hcop (Nat.gcd_dvd_left n (D * k)) (Nat.gcd_dvd_left n B)
