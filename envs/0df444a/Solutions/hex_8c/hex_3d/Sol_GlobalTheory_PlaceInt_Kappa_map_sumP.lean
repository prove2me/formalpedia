-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.map_sumP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:40:33.147169+00:00
-- url     : https://prove2.me/submissions/534f9c37-eadb-4712-b714-fea9ed9dbd99

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_62.hex_28.Thm_GlobalTheory_PlaceInt_Kappa_map_foldr
import Theorems.hex_bb.hex_28.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_ofFn_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Kappa
variable {V : Type} [CommRing V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d)
variable {B K h}
variable (B)
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution {n m : ℕ} {Q : Type} [AddCommGroup Q] (f : Pt V n d → Q) (f0 : f 0 = 0)
    (fadd : ∀ x y, GP x → GP y → f (addOf B.G.F x y) = f x + f y) {y : Fin m → Pt V n d} (hy : ∀ j, GP (y j)) :
    f (sumP B y) = ∑ j, f (y j) := by
  rw [sumP, map_foldr B f f0 fadd _ (constantCoeff_ofFn_eq_zero hy), List.map_ofFn, List.sum_ofFn]
  rfl
end GlobalTheory.PlaceInt.Kappa
