-- Prove2me | solution 1 for GlobalTheory.TwV.Model.adLawOfTie_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:50.296584+00:00
-- url     : https://prove2.me/submissions/59c6177a-7a0c-4a4f-a7ab-51cc0380e442

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Theorems.hex_86.hex_14.Thm_GlobalTheory_TwV_Model_adLawAt_of_clauses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Model
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}
namespace GlobalTheory.TwV.Model
theorem _root_.solution (hE : UnderTie fun A _ a => PtEx A a) (hA : UnderTie fun A _ a => ∀ i hi, PtAway A a i hi)
    (hL : UnderTie fun A dtU a => ∀ i hi, LevAt A dtU a i hi) (hR : UnderTie fun A _ a => RatLaw A a) (hS : UnderTie fun A _ a => SizeLaw A a)
    (hM : UnderTie fun {_ _ _ _ _ _ _ _ _ t u μ _} _ dtU _ => MuLaw t u μ dtU)
    (hI : UnderTie fun {_ _ _ _ _ _ _ _ _ t u μ _} A _ a => ∀ i hi β β' x x' z, IntOff (t.O u μ).S (xiAd A a i hi β β' x x' z)) :
    AdLawOfTie := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a Hp H
  exact ⟨xiAd A a, muOf t u μ dtU, adLawAt_of_clauses Hp H (hE A dtU a Hp H) (hA A dtU a Hp H) (hL A dtU a Hp H)
    (hR A dtU a Hp H) (hS A dtU a Hp H) (hM A dtU a Hp H) (hI A dtU a Hp H)⟩
end GlobalTheory.TwV.Model
