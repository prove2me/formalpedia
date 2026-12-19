-- Prove2me | solution 1 for AutobidInapprox.seq_poa_value_ratio_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:26:10.749485+00:00
-- url     : https://prove2.me/submissions/051c4387-7a25-4169-9d8b-5e11e4511eda

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_23.hex_1c.Thm_AutobidInapprox_poa_value_ratio_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ I.seqWelfare T x = 1 ∧
      I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * I.optAllocWelfare =
        (2 * ρ - 1) * I.seqWelfare T x + (ρ - 1) * (Fintype.card (Fin 2) : ℝ) * 0 := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hρv, hw, hopt⟩ := poa_value_ratio_tight M ρ hρ1 hρM
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  have hρ0 : ρ ≠ 0 := by linarith
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, hρv, hsw.trans hw, hopt, ?_⟩
  rw [hopt, hsw, hw]
  field_simp
  ring
