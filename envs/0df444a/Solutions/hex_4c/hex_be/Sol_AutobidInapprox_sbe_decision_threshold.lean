-- Prove2me | solution 1 for AutobidInapprox.sbe_decision_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:34:35.194705+00:00
-- url     : https://prove2.me/submissions/e854d199-19ef-4bb5-8daa-d098c6d2f35b

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_e7.hex_1f.Thm_AutobidInapprox_sequences_beat_equilibria
import Theorems.hex_10.hex_ec.Thm_AutobidInapprox_sbe_equilibrium_revenue_range

noncomputable section
open Classical
open AutobidInapprox

theorem solution (ε ρ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x) ↔ 2 ≤ ρ * (1 + ε) := by
  intro I
  obtain ⟨-, -, hopt, hwel, -⟩ := sequences_beat_equilibria ε hε hε1
  have hrange := sbe_equilibrium_revenue_range ε hε hε1
  have hex : ∃ m x, I.IsEquilibrium m x := by
    have h1 : (1 : ℝ) ∈ {r : ℝ | ∃ m x, I.IsEquilibrium m x ∧ r = I.revenue m x} := by
      rw [hrange]; constructor <;> linarith
    obtain ⟨m, x, heq, -⟩ := h1
    exact ⟨m, x, heq⟩
  constructor
  · rintro ⟨m, x, heq, hle⟩
    have hw := hwel m x heq
    rw [hopt] at hle
    rw [hw] at hle
    exact hle
  · intro hρ
    obtain ⟨m, x, heq⟩ := hex
    refine ⟨m, x, heq, ?_⟩
    have hw := hwel m x heq
    rw [hopt]
    rw [hw]
    exact hρ
