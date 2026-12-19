-- Prove2me | solution 1 for AutobidInapprox.sbe_responsive_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:08:03.032387+00:00
-- url     : https://prove2.me/submissions/1938f5dd-5b01-4de7-b771-989bb9421090

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_9d.hex_61.Thm_AutobidInapprox_sbe_responsive_escape
import Theorems.hex_e7.hex_1f.Thm_AutobidInapprox_sequences_beat_equilibria
import Theorems.hex_06.hex_66.Thm_AutobidInapprox_responsive_poa_two

noncomputable section
open Classical
open AutobidInapprox

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    sSup {w | ∃ m x, I.IsResponsive T α β μ m x ∧ w = I.seqWelfare T x} = 2 ∧
      I.optAllocWelfare = 2 ∧ ∀ m x, I.IsEquilibrium m x → I.welfare x = 1 + ε := by
  intro I
  obtain ⟨hV, -, hopt, heq, -⟩ := sequences_beat_equilibria ε hε hε1.le
  refine ⟨?_, hopt, heq⟩
  have hv : ∀ i j, 0 ≤ I.val i j := hV.1
  set W := {w | ∃ m x, I.IsResponsive T α β μ m x ∧ w = I.seqWelfare T x} with hW
  have hub : ∀ w ∈ W, w ≤ 2 := by
    rintro w ⟨m, x, h, rfl⟩
    rw [← hopt]; exact (responsive_poa_two I hv T α β μ m x h).2
  have hmem : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 2 - θ * (1 - ε) ∈ W := by
    intro θ h0 h1
    obtain ⟨hR, hw⟩ := sbe_responsive_escape ε hε hε1 μ hμ0 hμ1 α β hα hβ T hT θ h0 h1
    exact ⟨_, _, hR, hw.symm⟩
  have hne : W.Nonempty := ⟨_, hmem 1 one_pos le_rfl⟩
  apply le_antisymm (csSup_le hne hub)
  by_contra hlt
  push_neg at hlt
  set S := sSup W
  have hpos : 0 < 1 - ε := by linarith
  -- pick θ with 2 - θ(1-ε) > S
  set θ := min 1 ((2 - S) / (2 * (1 - ε))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : θ * (1 - ε) ≤ (2 - S) / 2 := by
    have := min_le_right 1 ((2 - S) / (2 * (1 - ε)))
    calc θ * (1 - ε) ≤ (2 - S) / (2 * (1 - ε)) * (1 - ε) :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = (2 - S) / 2 := by field_simp
  have := le_csSup ⟨2, hub⟩ (hmem θ hθ0 hθ1)
  linarith
