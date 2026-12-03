-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.ck_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:56:07.079901+00:00
-- url     : https://prove2.me/submissions/c446f7af-c480-4a4e-ba0d-5ac016ba6037

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_1f.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_divCycle_support_finite
import Theorems.hex_b1.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_cycEval_ratDiv
import Theorems.hex_84.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_cycNum_int_and_comb
import Theorems.hex_e9.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_cycEval_ratDiv_d916b441ca86
import Theorems.hex_96.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_divCycle_support_finite_8449e904c3ec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
    (T : LocPair ι O (Fin r)) (P : Ideal (MRing ι O)) (k : ℕ) (Q : List (K → ℤ)) :
    ((T.ck P k Q : ℤ) : ℝ) = ∑ i, (cycNum (divCycle P (T.f i)) (Sum.elim T.x T.x')
        (MvPolynomial.map (Int.castRingHom ℝ) (psumExpansion r k i)) Q -
      cycNum (divCycle P (T.g i)) (Sum.elim T.x T.x')
        (MvPolynomial.map (Int.castRingHom ℝ) (psumExpansion r k i)) Q) := by
  have hint := fun Z hZ H =>
    (cycNum_int_and_comb O K ι (Fin r ⊕ Fin r) (Sum.elim T.x T.x') Q).1 Z hZ H
  unfold LocPair.ck pairNum
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cycEval_ratDiv, hint _ (divCycle_support_finite P _), hint _ (divCycle_support_finite P _)]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
