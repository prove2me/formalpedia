-- Prove2me | solution 1 for AutobidInapprox.decision_rho_two_sharp_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:37.713734+00:00
-- url     : https://prove2.me/submissions/66423572-6a42-4aea-a96c-1ee619e043bc

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_e7.hex_1f.Thm_AutobidInapprox_sequences_beat_equilibria
import Theorems.hex_2e.hex_8e.Thm_AutobidInapprox_sbe_approx_equilibria
import Theorems.hex_ae.hex_85.Thm_AutobidInapprox_sbe_approx_revenue

noncomputable section
open Classical
open AutobidInapprox

namespace DRTA

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

end DRTA

open DRTA

theorem solution (ρ : ℝ) (hρ : ρ < 2) :
    ∃ I : Instance (Fin 2) (Fin 2), (∀ i j, 0 ≤ I.val i j) ∧ I.NoReserve ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        (∃ m x, I.IsApproxEquilibrium β m x) ∧
        ¬ ∃ m x, I.IsApproxEquilibrium β m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  set ε : ℝ := min 1 ((2 - ρ) / 4) with hεdef
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (2 - ρ) / 4 := min_le_right _ _
  have hρε : ρ * (1 + ε) < 2 := by
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  have hopt : (PI ε).optAllocWelfare = 2 := (sequences_beat_equilibria ε hε hε1).2.2.1
  refine ⟨PI ε, ?_, ⟨fun _ => rfl, fun _ _ => rfl⟩, ε / 5, by positivity, fun β hβ0 hβ => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
  have hβh : β < 1 / 2 := by linarith
  have hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2 := by nlinarith [sq_nonneg β]
  refine ⟨?_, ?_⟩
  · exact ⟨_, _, ((sbe_approx_revenue ε β hε hε1 hβ0 hβh hβε).2).1⟩
  · rintro ⟨m, x, h, hle⟩
    have hw : (PI ε).welfare x = 1 + ε := sbe_approx_equilibria ε β hε hε1 hβ0 hβh hβε m x h
    rw [hopt, hw] at hle
    linarith
