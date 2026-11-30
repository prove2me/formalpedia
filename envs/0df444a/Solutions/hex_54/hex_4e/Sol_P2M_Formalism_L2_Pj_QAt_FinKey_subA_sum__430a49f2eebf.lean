-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_QAt_FinKey_subA_sum__430a49f2eebf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:44:19.33548+00:00
-- url     : https://prove2.me/submissions/706fbd70-4434-49e0-a05f-774931fa897b

import Definitions.hex_78.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinKey
import Definitions.hex_f9.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_ExistsCoeffNormOne
import Theorems.hex_09.hex_ee.Thm_Formalism_L2_Pj_QAt_FinKey_subA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FreeQuotientRank MvPolynomial
open Formalism.L2.Pj.QAt.FinKey
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
namespace Formalism.L2.Pj.QAt.FinKey
theorem _root_.solution {K : Type} [Field K] (A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K)
    (τ : E →+* ℂ) (i l : Fin (Dw.mult τ)) :
    (∑ z : ArcLt Dw, C (subA A ⟨τ, i, l⟩ z) * (X z : MvPolynomial (ArcLt Dw) K)) =
      ∑ k : Fin (Dw.mult τ), C (A τ k l) * X ⟨τ, i, k⟩ := subA_sum A ⟨τ, i, l⟩
end Formalism.L2.Pj.QAt.FinKey
