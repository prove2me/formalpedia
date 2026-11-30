-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.row_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:24.903449+00:00
-- url     : https://prove2.me/submissions/14b1c896-cf06-486d-a06a-b7ad57a40d9b

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_91.hex_18.Thm_GlobalTheory_WeightOrderLemmas_cover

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
theorem _root_.solution (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) :
    ∃ ρ : Row Ix Dw.p Dw.q, ∀ b : Fin n, fw Dw he (ρ, b) = ⟨σ, i, b⟩ := by
  rcases cover he σ with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨(t, Sum.inl (Fin.cast (mult_pl Dw he _) i)), fun _ => rfl⟩
  · exact ⟨(t, Sum.inr (Fin.cast (mult_conj Dw he _) i)), fun _ => rfl⟩
end GlobalTheory.WeightOrderLemmas
