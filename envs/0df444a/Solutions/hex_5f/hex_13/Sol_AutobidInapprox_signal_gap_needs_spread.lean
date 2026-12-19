-- Prove2me | solution 1 for AutobidInapprox.signal_gap_needs_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:59:09.525574+00:00
-- url     : https://prove2.me/submissions/7b439c80-94ad-48da-a99b-770c55da3c08

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
import Theorems.hex_1b.hex_6a.Thm_AutobidInapprox_signal_poa_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (hW : 0 < I.welfare x)
    (hgap : 2 * I.welfare x ≤ (1 + γ) * I.optAllocWelfare) :
    ∃ i i', m i' ≤ γ * m i := by
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  have hm1 : ∀ i, 1 ≤ m i := fun i => (heq.1 i).1
  have hmin0 : 0 < m imin := by linarith [hm1 imin]
  set κ : ℝ := m imax / m imin with hκdef
  have hk0 : 0 ≤ κ := div_nonneg (by linarith [hm1 imax]) hmin0.le
  have hκ : ∀ i i', m i ≤ κ * m i' := by
    intro i i'
    have h1 : m i ≤ m imax := himax i (Finset.mem_univ _)
    have h2 : m imin ≤ m i' := himin i' (Finset.mem_univ _)
    calc m i ≤ m imax := h1
      _ = κ * m imin := by rw [hκdef]; field_simp
      _ ≤ κ * m i' := mul_le_mul_of_nonneg_left h2 hk0
  have hκ1 : 1 ≤ κ := by
    rw [hκdef, le_div_iff₀ hmin0, one_mul]; exact himax imin (Finset.mem_univ _)
  have hpoa := signal_poa_spread I hv γ hγ0 hγ1.le hsig m x heq hfull κ hκ
  have hMg : 0 ≤ κ - γ := by linarith
  have h1 : (κ - γ) * (2 * I.welfare x) ≤ (1 + γ) * ((2 * κ - 1 - γ * κ) * I.welfare x) := by
    have a := mul_le_mul_of_nonneg_left hgap hMg
    have b := mul_le_mul_of_nonneg_left hpoa (show (0:ℝ) ≤ 1 + γ by linarith)
    nlinarith
  have h2 : 0 ≤ (1 - γ) * (γ * κ - 1) * I.welfare x := by nlinarith
  have h3 : 0 ≤ (1 - γ) * (γ * κ - 1) := by
    by_contra hcon; push Not at hcon
    have := mul_neg_of_neg_of_pos hcon hW; linarith
  have h4 : 0 ≤ γ * κ - 1 := by
    by_contra hcon; push Not at hcon
    have := mul_neg_of_pos_of_neg (show (0:ℝ) < 1 - γ by linarith) hcon; linarith
  refine ⟨imax, imin, ?_⟩
  have : 1 ≤ γ * (m imax / m imin) := by rw [← hκdef]; linarith
  rw [mul_div_assoc', le_div_iff₀ hmin0] at this
  linarith
