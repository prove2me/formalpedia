-- Prove2me | solution 1 for GlobalTheory.T.cm_trace_form_imaginary_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:28:08.874602+00:00
-- url     : https://prove2.me/submissions/68063947-c3a8-415e-b2ed-3ed2ecee801e

import Mathlib
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPart
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_7a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPartStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_6b.Thm_GlobalTheory_trace_riemannForm_eq_im


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ →
    ∀ (n : ℕ) (e : Fin n ≃ I) (t₁ : E) (ρ : ℝ), (∀ i, φ i t₁ = -Complex.I * ((ρ / 2 : ℝ) : ℂ)) →
    ∀ (a : FR E) (x y : E), ((Algebra.trace ℚ E ((a : E) * t₁ * x * bar y) : ℚ) : ℝ) =
      (∑ j, (φ (e j) (a : E) * (ρ : ℂ)) * φ (e j) x * starRingEnd ℂ (φ (e j) y)).im := by
  first | exact @GlobalTheory.trace_riemannForm_eq_im | exact GlobalTheory.trace_riemannForm_eq_im | (intros; apply GlobalTheory.trace_riemannForm_eq_im <;> assumption)
end _root_.GlobalTheory.T
