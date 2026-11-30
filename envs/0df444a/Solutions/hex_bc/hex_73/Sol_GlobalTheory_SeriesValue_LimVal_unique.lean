-- Prove2me | solution 1 for GlobalTheory.SeriesValue.LimVal.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:17:46.340531+00:00
-- url     : https://prove2.me/submissions/825b0a8f-3cfb-42c1-9047-edaf714a3af1

import Mathlib
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAlgHomValuationSubring
import Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLieCoordinates
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueJet
import Theorems.hex_35.hex_a1.Thm_GlobalTheory_SeriesValue_HasVal_unique
import Theorems.hex_ba.hex_e2.Thm_GlobalTheory_SeriesValue_nilpotent_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SeriesValue
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer GlobalTheory.ChartBaseChange GlobalTheory.TorsionCharacter ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev addOf)
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
variable {O : Type} [CommRing O] [Algebra V O]
variable {x : Fam G (Fin d)} {u : PS O 1 d} {A : Type} [CommRing A] [Algebra O A]
variable {p : O}
namespace GlobalTheory.SeriesValue
namespace LimVal
theorem _root_.solution [IsLocalRing V] (hx : IsUnivChart G d x) [IsHausdorff (Ideal.span {algebraMap O A p}) A]
    {g : Spec (CommRingCat.of A) ⟶ G.left} {k k' : A} (h : LimVal x u p g k) (h' : LimVal x u p g k') : k = k' := by
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := Ideal.span {algebraMap O A p}) _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.1 ((h _ (Ideal.Quotient.mkₐ O _) (nilpotent_quot p n)).unique hx
    (h' _ (Ideal.Quotient.mkₐ O _) (nilpotent_quot p n)))
end LimVal
end GlobalTheory.SeriesValue
