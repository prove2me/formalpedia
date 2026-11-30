-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.degC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:55:16.886128+00:00
-- url     : https://prove2.me/submissions/467aa1a1-80b4-48de-a2a4-1cfd2cb0c8b7

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula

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
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (a : (E →+* ℂ) × ℕ → ℕ) (t : Ix) : degC Dw pl a t = ∑ j, aa Dw pl a (t, Sum.inr j) := by
  unfold degC
  rw [Fin.sum_univ_eq_sum_range (fun i => a (ComplexEmbedding.conjugate (pl t), i)), mult_conj Dw he,
    ← Fin.sum_univ_eq_sum_range (fun i => a (ComplexEmbedding.conjugate (pl t), i))]
  rfl
end GlobalTheory.WeightOrderLemmas
