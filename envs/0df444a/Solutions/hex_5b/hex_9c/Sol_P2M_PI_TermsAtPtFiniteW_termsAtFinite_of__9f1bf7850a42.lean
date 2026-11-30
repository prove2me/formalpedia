-- Prove2me | solution 1 for P2M_PI_TermsAtPtFiniteW_termsAtFinite_of__9f1bf7850a42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:27.835185+00:00
-- url     : https://prove2.me/submissions/32e83de0-c89b-4f53-b87c-cca68526efab

import Mathlib
import Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
import Definitions.hex_61.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_TermsAtFiniteOf
import Theorems.hex_a1.hex_28.Thm_PI_TermsAtPtFiniteW_sigOK_holds
import Theorems.hex_b4.hex_1c.Thm_PI_TermsAtPtFiniteW_termsAtFinite_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (hR : ZhatReduce) (hF : FixedZhatFinite) (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) (w : Point D.host.E (D.R.rS + 1)) :
    {t : TermsOf D u' F0 Λ | AtPt Λ (lf D F0) (PD D Λ (lf D F0) u') t w}.Finite :=
  termsAtFinite_of hR hF D u u' (sigOK_holds D) F0 Λ hΛ w
end PI.TermsAtPtFiniteW
