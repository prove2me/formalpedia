-- Prove2me | solution 1 for GlobalTheory.T.constant_term_translate_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:36:08.881463+00:00
-- url     : https://prove2.me/submissions/acdd4204-4fc8-4fc4-8c9b-4fc75d9defb2

import Mathlib
import Definitions.hex_90.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormula
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_72.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormulaStatement
import Theorems.hex_87.hex_16.Thm_GlobalTheory_CompanionTheory_CTFin_constTerm_unip_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (φ : Sm E a), (∀ (γ : GL (Fin a) E) (g : GA E a), φ.1 (ratGL E a γ * g) = φ.1 g) → IsOpen {k | finRep E a k φ = φ} → ∀ [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → ∀ (y : BlockIx a r → Ad E) (g : GA E a), ∫ x in 𝓕, φ.1 (unip x * (unip y * g)) ∂μ = ∫ x in 𝓕, φ.1 (unip x * g) ∂μ := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.constTerm_unip_left | exact GlobalTheory.CompanionTheory.CTFin.constTerm_unip_left | (intros; apply GlobalTheory.CompanionTheory.CTFin.constTerm_unip_left <;> assumption)
end _root_.GlobalTheory.T
