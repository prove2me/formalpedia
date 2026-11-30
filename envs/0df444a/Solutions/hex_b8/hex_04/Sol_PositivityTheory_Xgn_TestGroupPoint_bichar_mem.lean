-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.bichar_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:43.287963+00:00
-- url     : https://prove2.me/submissions/581ab856-619e-47a6-836e-0ed6a063c15c

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b5.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairGeo
import Definitions.hex_77.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TensOfBc
import Theorems.hex_3b.hex_ad.Thm_PositivityTheory_HtPt_Twpair_bichar_mem_prodSpan
import Theorems.hex_73.hex_c6.Thm_PositivityTheory_HtPt_Twpair_henselian
import Theorems.hex_a9.hex_f8.Thm_PositivityTheory_HtPt_Twpair_prime_eq_bot_or_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {C RC : Type} [Field C] [IsAlgClosed C] [CommRing RC] [IsDomain RC] [Algebra RC C]
    {v : Valuation C NNReal} (hv : v.Integers RC) {T : Type} [CommGroup T] [Finite T] (Γ : QFGroup RC T)
    (β : T →* T →* RCˣ) (s : Γ((Γ.G ⊗ Γ.G).left, ⊤))
    (hs : ∀ a b, valAt (lift (Γ.pt a) (Γ.pt b)).left ⊤ le_top s = algebraMap RC _ ((β a b : RCˣ) : RC)) :
    (fun z : T × T => ((β z.1 z.2 : RCˣ) : RC)) ∈ prodSpan (Γ.btOrder ⊤) := by
  haveI : ValuationRing RC := ValuationRing.of_integers v hv
  exact PositivityTheory.HtPt.Twpair.bichar_mem_prodSpan (PositivityTheory.HtPt.Twpair.henselian hv)
    (fun P => (PositivityTheory.HtPt.Twpair.prime_eq_bot_or_maximal hv P.asIdeal).imp id fun h => PrimeSpectrum.ext h)
    Γ β s hs
end PositivityTheory.Xgn.TestGroupPoint
