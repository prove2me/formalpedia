-- Prove2me | solution 1 for AutobidInapprox.decision_trivial_rho_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:27:29.941286+00:00
-- url     : https://prove2.me/submissions/391a362a-ea3c-4e33-a94b-3c3782c4a80d

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_a8.hex_6e.Thm_AutobidInapprox_proposition_2_6

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (ρ : ℝ) (hρ : 2 ≤ ρ)
    (hex : ∃ m x, I.IsEquilibrium m x) :
    ∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  obtain ⟨m, x, heq⟩ := hex
  have hpoa := proposition_2_6 I hv hNR m x heq
  have hw : 0 ≤ I.welfare x := by
    unfold Instance.welfare
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (heq.2.1 i j).1 (hv i j)
  refine ⟨m, x, heq, hpoa.trans ?_⟩
  nlinarith
