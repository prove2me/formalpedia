-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Lines.conjLine_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:31:50.655392+00:00
-- url     : https://prove2.me/submissions/febe0f41-c9a4-4bed-9d39-e29a23a0368e

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlue
import Theorems.hex_e7.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_conj_contDiff
import Theorems.hex_ad.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_conj_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Lines
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw.Lines
theorem _root_.solution (A : HermLine ι) (hA : IsSmoothHerm A) : IsSmoothHerm (conjLine A) := by
  have hA' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A.h
      {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := hA
  exact hA'.comp (s := {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (conj_contDiff (T := Σ k, ι k)).contDiffOn fun z hz k => conj_ne (hz k)
end GlobalTheory.CompanionTheory.Ar.Tw.Lines
