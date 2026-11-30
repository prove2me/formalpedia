-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Lines.twLine_vMinus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:05.012625+00:00
-- url     : https://prove2.me/submissions/dd74ddb9-259b-45bd-b685-4c9e44582b9f

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlue
import Theorems.hex_f0.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_chi_vMinus
import Theorems.hex_ad.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_conj_ne
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_glue_block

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
theorem _root_.solution (p : ℕ) (hp : p ≠ 0) (A : HermLine ι) (z : (Σ k, ι k) → ℂ)
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : (twLine p A).h (glue z (vMinus p)) = (conjLine A).h z := by
  change twH p A _ = A.h fun q => starRingEnd ℂ (z q)
  have hv : vMinus p 1 ≠ 0 := by simp [vMinus]
  have ho : basePart₂ (glue z (vMinus p)) = z := rfl
  rw [twH, if_pos (glue_block hz hv), chi_vMinus p hp, ho]
  simp only [zero_mul, sub_zero, one_mul, zero_add]
  exact Real.exp_log (A.pos _ fun k => conj_ne (hz k))
end GlobalTheory.CompanionTheory.Ar.Tw.Lines
