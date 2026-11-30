-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.exists_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:55:42.579874+00:00
-- url     : https://prove2.me/submissions/f14d1465-f930-4758-899d-f15ced6ed0ed

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution (A : HermLine ι) (hA : IsSmoothHerm A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : (Σ k, ι k) → ℂ, (∀ p, ‖w p‖ ≤ 1) → (∀ k, ∃ i, ‖w ⟨k, i⟩‖ = 1) → δ ≤ A.h w := by
  let S : Set ((Σ k, ι k) → ℂ) := {w | (∀ p, ‖w p‖ ≤ 1) ∧ ∀ k, ∃ i, ‖w ⟨k, i⟩‖ = 1}
  have hcl : IsClosed S := by
    have e : S = (⋂ p, {w : (Σ k, ι k) → ℂ | ‖w p‖ ≤ 1}) ∩ ⋂ k, ⋃ i, {w | ‖w ⟨k, i⟩‖ = 1} := by
      ext w
      simp [S]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun p => isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun k => isClosed_iUnion_of_finite fun i => isClosed_eq (by fun_prop) continuous_const)
  have hS : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : (Σ k, ι k) → ℂ) 1) hcl fun w hw => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hw.1
  have hne : ∀ w ∈ S, ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 := by
    intro w hw k
    obtain ⟨i, hi⟩ := hw.2 k
    refine ⟨i, fun h0 => ?_⟩
    simp [h0] at hi
  have hcont : ContinuousOn A.h S := hA.continuousOn.mono fun w hw => hne w hw
  by_cases hS0 : S.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hS.exists_isMinOn hS0 hcont
    exact ⟨A.h w₀, A.pos w₀ (hne w₀ hw₀), fun w h₁ h₂ => hmin ⟨h₁, h₂⟩⟩
  · exact ⟨1, one_pos, fun w h₁ h₂ => absurd ⟨w, h₁, h₂⟩ hS0⟩
end GlobalTheory.CompanionTheory.Ar.ArchBd
