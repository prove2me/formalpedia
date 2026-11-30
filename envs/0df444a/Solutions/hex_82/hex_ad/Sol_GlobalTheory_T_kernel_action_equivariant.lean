-- Prove2me | solution 1 for GlobalTheory.T.kernel_action_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:57:19.157018+00:00
-- url     : https://prove2.me/submissions/ba5ff7b7-ebd3-4e8d-b186-de1d66726be4

import Mathlib
import Definitions.hex_c0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariant
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Theorems.hex_16.hex_29.Thm_GlobalTheory_CompanionTheory_WaveMult_act_kReg_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LgFacts → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (κ : Mat n → (E.V →L[ℂ] E.V)) (f : Mat n → E.V), KReg κ → ContinuousOn f (GLs n) → (∀ y ∈ GLs n, ∀ k₁ : Matrix.unitaryGroup (Fin n) ℂ, κ (k₁.1 * y) = E.ρ k₁ * κ y) → ContinuousOn (act μ E κ f) (GLs n) ∧ ∀ x ∈ GLs n, ∀ k₂ : Matrix.unitaryGroup (Fin n) ℂ, act μ E κ f (x * k₂.1) = E.ρ k₂⁻¹ (act μ E κ f x) := by
  first | exact @GlobalTheory.CompanionTheory.WaveMult.act_kReg_section | exact GlobalTheory.CompanionTheory.WaveMult.act_kReg_section | (intros; apply GlobalTheory.CompanionTheory.WaveMult.act_kReg_section <;> assumption)
end _root_.GlobalTheory.T
