-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GroupLaw.bi_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:18:50.412435+00:00
-- url     : https://prove2.me/submissions/182008a4-d305-4cd1-b7ed-f817b40d8295

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_CompanionTheory_GroupLaw_bi_of_fam
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
variable {A}
namespace GlobalTheory.CompanionTheory.GroupLaw
theorem _root_.solution {Y : Over (Sp R)} (m p q : Y ⟶ A) (sY : Stein (OAff Y.hom)) (pY : Par (OAff Y.hom))
    (hO : Function.Bijective fun x : HO1 A.hom × HO1 A.hom ↦ PO p x.1 + PO q x.2)
    (hF : Function.Bijective fun x : GlobForm A.hom × GlobForm A.hom ↦ PF p x.1 + PF q x.2)
    (mO : ∀ c, PO m c = PO p c + PO q c) (mF : ∀ c, PF m c = PF p c + PF q c)
    (mH : ∀ c, PH m c = PH p c + PH q c) : Bi (OAff A.hom) :=
  bi_of_fam ![m, p, q] 0 1 2 sY pY hO hF mO mF mH
end GlobalTheory.CompanionTheory.GroupLaw
