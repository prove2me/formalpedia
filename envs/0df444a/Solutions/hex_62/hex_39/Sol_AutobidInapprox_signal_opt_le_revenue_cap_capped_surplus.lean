-- Prove2me | solution 1 for AutobidInapprox.signal_opt_le_revenue_cap_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:47:35.073416+00:00
-- url     : https://prove2.me/submissions/32c53386-98ef-4ea4-81a1-630b480f5546

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
import Theorems.hex_d6.hex_dc.Thm_AutobidInapprox_signal_poa_cap_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    (I.M - γ) * I.optAllocWelfare ≤
      (2 * I.M - 1 - γ * I.M) * I.revenue m x + I.M * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have h1 := signal_poa_cap_capped_surplus I hv γ hγ1 hsig m x heq hfull
  have hbind := heq.2.2.2.2.2
  have hRW : I.welfare x - I.revenue m x = ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    unfold Instance.welfare Instance.revenue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hmi
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hbind i hmi, sub_self]
  have hW : I.welfare x = I.revenue m x + ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hW] at h1
  linarith
