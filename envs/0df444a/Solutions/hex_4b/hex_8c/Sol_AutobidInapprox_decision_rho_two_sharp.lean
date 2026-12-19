-- Prove2me | solution 1 for AutobidInapprox.decision_rho_two_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:36:26.32083+00:00
-- url     : https://prove2.me/submissions/5fa3a0a0-c366-4216-9335-d3d9bac8f76e

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_4c.hex_be.Thm_AutobidInapprox_sbe_decision_threshold
import Theorems.hex_10.hex_ec.Thm_AutobidInapprox_sbe_equilibrium_revenue_range

noncomputable section
open Classical
open AutobidInapprox

namespace DRTS

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

end DRTS

open DRTS

theorem solution (ρ : ℝ) (hρ : ρ < 2) :
    ∃ I : Instance (Fin 2) (Fin 2), (∀ i j, 0 ≤ I.val i j) ∧ I.NoReserve ∧
      (∃ m x, I.IsEquilibrium m x) ∧
      ¬ ∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  set ε : ℝ := min 1 ((2 - ρ) / 4) with hεdef
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (2 - ρ) / 4 := min_le_right _ _
  have hρε : ρ * (1 + ε) < 2 := by
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨PI ε, ?_, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
  · have hrange := sbe_equilibrium_revenue_range ε hε hε1
    have h1 : (1 : ℝ) ∈ {r : ℝ | ∃ m x, (PI ε).IsEquilibrium m x ∧ r = (PI ε).revenue m x} := by
      exact (Set.ext_iff.mp hrange 1).2 ⟨le_rfl, by linarith⟩
    obtain ⟨m, x, heq, -⟩ := h1
    exact ⟨m, x, heq⟩
  · intro h
    have := (sbe_decision_threshold ε ρ hε hε1).1 h
    linarith
