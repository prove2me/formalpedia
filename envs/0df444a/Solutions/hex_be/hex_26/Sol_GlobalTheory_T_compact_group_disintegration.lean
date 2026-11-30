-- Prove2me | solution 1 for GlobalTheory.T.compact_group_disintegration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:28.54905+00:00
-- url     : https://prove2.me/submissions/0e6bde31-2a7b-4f6b-b7cd-6e1ca9c78bf6

import Mathlib
import Definitions.hex_98.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegration
import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegrationStatement
import Theorems.hex_f2.hex_42.Thm_GlobalTheory_CompanionTheory_ConeHaar_leftInvariant_of_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ K X : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (e : K →* Γ) (_ : Continuous e) [MeasurableSpace X] (ρ : Measure X) [SFinite ρ] (s : X → Γ) (_ : Measurable s) (_ : ρ ≠ 0) (_ : ∀ g : Γ, ∃ a : X → X, Measurable a ∧ Measure.map a ρ = ρ ∧ ∀ᵐ x ∂ρ, ∃ k, g * s x = s (a x) * e k) (_ : ∀ A : Set Γ, IsCompact A → ρ (s ⁻¹' (A * Set.range e)) < ⊤) (μ : Measure Γ) [μ.IsHaarMeasure], ∃ c : ℝ, 0 < c ∧ ∀ F : Γ → ℂ, Continuous F → HasCompactSupport F → (∀ y k, F (y * e k) = F y) → ∫ y, F y ∂μ = c * ∫ x, F (s x) ∂ρ := by
  first | exact @GlobalTheory.CompanionTheory.ConeHaar.leftInvariant_of_section | exact GlobalTheory.CompanionTheory.ConeHaar.leftInvariant_of_section | (intros; apply GlobalTheory.CompanionTheory.ConeHaar.leftInvariant_of_section <;> assumption)
end _root_.GlobalTheory.T
