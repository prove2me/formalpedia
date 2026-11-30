-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:34:59.373778+00:00
-- url     : https://prove2.me/submissions/95ecad9b-7799-4114-8b52-44db2e1638d0

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_64.hex_42.Thm_GlobalTheory_WeightOrderLemmas_psi_conj
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_WeightOrderLemmas_conj_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (σ : E →+* ℂ) : (∃ t, pl t = σ) ∨ ∃ t, ComplexEmbedding.conjugate (pl t) = σ := by
  by_cases h : InPsi H σ
  · exact Or.inl ((he.2 _).1 h)
  · obtain ⟨t, ht⟩ := (he.2 _).1 (psi_conj h)
    exact Or.inr ⟨t, by rw [ht, conj_conj]⟩
end GlobalTheory.WeightOrderLemmas
