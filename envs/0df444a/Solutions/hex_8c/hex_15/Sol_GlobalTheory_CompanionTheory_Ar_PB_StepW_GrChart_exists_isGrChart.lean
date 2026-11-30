-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_isGrChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:54:13.376138+00:00
-- url     : https://prove2.me/submissions/9998767e-4f91-48e5-8e4b-f7b4ab27f796

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Theorems.hex_1d.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution : ∀ (N j : ℕ) (i : Fin N) (I₀ : Finset (Fin N)), j ≤ N → IsStepRows N j i I₀ →
    ∃ C B, IsGrChart N j i I₀ C B := by
  intro N j i I₀ _ hI₀
  have hI : I₀.card = (stepCols N j i).card ∧
      I₀ ⊆ (if (i : ℕ) + 1 ≤ j then wIdx N j else omIdx N j) := hI₀
  have hlt := i.isLt
  by_cases hij : (i : ℕ) + 1 ≤ j
  · rw [if_pos hij] at hI
    have hS : stepCols N j i ⊆ wIdx N j := by
      intro a ha
      simp only [stepCols, wIdx, if_pos hij, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.1
    have hin : ∀ a ∈ wIdx N j, ∀ b ∈ wIdx N j, ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) := by
      intro a ha b hb
      simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
    have hout : ∀ a ∈ wIdx N j, ∀ b, b ∉ wIdx N j → ¬ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) := by
      intro a ha b hb
      simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
    obtain ⟨C, B, hCB⟩ := core j (wIdx N j) (stepCols N j i) I₀ hS hI.2 hI.1 hin hout
    refine ⟨C, B, ?_⟩
    intro h a w hbd _ ha hw hw0
    refine hCB h a w hbd ha (fun I hc hsub => hw I ?_) hw0
    show I.card = (stepCols N j i).card ∧ I ⊆ (if (i : ℕ) + 1 ≤ j then wIdx N j else omIdx N j)
    rw [if_pos hij]
    exact ⟨hc, hsub⟩
  · rw [if_neg hij] at hI
    have hS : stepCols N j i ⊆ omIdx N j := by
      intro a ha
      simp only [stepCols, omIdx, if_neg hij, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
    have hin : ∀ a ∈ omIdx N j, ∀ b ∈ omIdx N j, ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) := by
      intro a ha b hb
      simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
    have hout : ∀ a ∈ omIdx N j, ∀ b, b ∉ omIdx N j → ¬ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) := by
      intro a ha b hb
      simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
    obtain ⟨C, B, hCB⟩ := core j (omIdx N j) (stepCols N j i) I₀ hS hI.2 hI.1 hin hout
    refine ⟨C, B, ?_⟩
    intro h a w hbd _ ha hw hw0
    refine hCB h a w hbd ha (fun I hc hsub => hw I ?_) hw0
    show I.card = (stepCols N j i).card ∧ I ⊆ (if (i : ℕ) + 1 ≤ j then wIdx N j else omIdx N j)
    rw [if_neg hij]
    exact ⟨hc, hsub⟩
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
