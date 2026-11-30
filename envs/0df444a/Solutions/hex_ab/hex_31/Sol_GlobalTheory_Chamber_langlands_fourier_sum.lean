-- Prove2me | solution 1 for GlobalTheory.Chamber.langlands_fourier_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:51.738209+00:00
-- url     : https://prove2.me/submissions/7d2b7a7f-3423-4db3-b473-95482ec09096

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero
import Theorems.hex_1b.hex_46.Thm_GlobalTheory_Chamber_LanglandsFourier_gamP_eq_zero
import Theorems.hex_d0.hex_67.Thm_GlobalTheory_Chamber_LanglandsFourier_wt_mem_aMQ
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Chamber_IsPar_wt_ne_zero
import Theorems.hex_b4.hex_5a.Thm_GlobalTheory_T_gamma_integral_alternating_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory.Chamber.LanglandsFourier
namespace GlobalTheory.Chamber
theorem _root_.solution : ∀ (k : ℕ) (P S : Finset (SV k)), IsPar P → S ⊆ P → S ≠ P → ∀ l ∈ generic k,
    ∑ R ∈ between P S, (-1 : ℂ) ^ (P \ R).card * epsHat P R l * eps R S l = 0 := by
  intro k P S hP hS hne l hl
  obtain ⟨-, hF⟩ := GlobalTheory.T.gamma_integral_alternating_sum k P S 0 hP hS
  have hF := hF l hl
  simp only [map_zero, sub_zero, eL, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hF
  rw [← hF]
  obtain ⟨u, hu⟩ : ∃ u, u ∈ P \ S := by
    by_contra h; push_neg at h
    exact hne (Subset.antisymm hS fun u hu => by by_contra h'; exact h u (mem_sdiff.2 ⟨hu, h'⟩))
  haveI : Nontrivial (aMQ (aP P) S) :=
    ⟨⟨⟨_, wt_mem_aMQ P S hS (mem_sdiff.1 hu).1⟩, 0, fun e => hP.wt_ne_zero hS hu (congrArg Subtype.val e)⟩⟩
  apply integral_eq_zero_of_ae
  have hae : ∀ᵐ H : aMQ (aP P) S, H ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hae] with H hH
  rw [gamP_eq_zero P S hP hS H H.2 (fun e => hH (Subtype.ext e))]
  simp
end GlobalTheory.Chamber
