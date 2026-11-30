-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:16.032714+00:00
-- url     : https://prove2.me/submissions/1635ff8e-5c9e-4d53-9dad-725c71cf5eec

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution {s0 s : Fin 2 → F} (h0 : s0 ≠ 0) (hs : s ≠ 0) (hd : s0 0 * s 1 - s0 1 * s 0 = 0) :
    ∃ c : F, c ≠ 0 ∧ s = c • s0 := by
  by_cases a : s0 0 = 0
  · have b : s0 1 ≠ 0 := fun b => h0 (by funext i; fin_cases i <;> simp [a, b])
    have hs0 : s 0 = 0 := by
      rw [a, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.1 hd).resolve_left b
    refine ⟨s 1 / s0 1, fun hc => hs ?_, ?_⟩
    · have : s 1 = 0 := by rw [div_eq_zero_iff] at hc; exact hc.resolve_right b
      funext i; fin_cases i <;> simp [hs0, this]
    · funext i; fin_cases i <;> simp [hs0, a, b]
  · refine ⟨s 0 / s0 0, fun hc => hs ?_, ?_⟩
    · have e0 : s 0 = 0 := by rw [div_eq_zero_iff] at hc; exact hc.resolve_right a
      have e1 : s 1 = 0 := by
        rw [e0, mul_zero, sub_zero] at hd
        exact (mul_eq_zero.1 hd).resolve_left a
      funext i; fin_cases i <;> simp [e0, e1]
    · funext i
      fin_cases i
      · simp [a]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hd
end UpperTheory.Esk.HeightsOnQuotientLemmas
