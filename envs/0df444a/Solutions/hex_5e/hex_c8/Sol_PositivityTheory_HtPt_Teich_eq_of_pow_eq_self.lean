-- Prove2me | solution 1 for PositivityTheory.HtPt.Teich.eq_of_pow_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:23.311988+00:00
-- url     : https://prove2.me/submissions/f9173441-810b-4a4b-bcdd-d153219883b2

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_52.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowEqSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Teich
namespace PositivityTheory.HtPt.Teich
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (q : ℕ)
    (hq : (q : IsLocalRing.ResidueField O) = 0) {x y : O} (hx : x ^ q = x) (hy : y ^ q = y)
    (h : IsLocalRing.residue O x = IsLocalRing.residue O y) : x = y := by
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hgeom := geom_sum₂_mul x y q
  rw [hx, hy] at hgeom
  have hS : (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) = 1 := by
    have hmul : (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) * (x - y) = 1 * (x - y) := by
      rw [hgeom, one_mul]
    exact mul_right_cancel₀ hsub hmul
  have hres := congrArg (IsLocalRing.residue O) hS
  rw [map_sum, map_one] at hres
  simp only [map_mul, map_pow, ← h] at hres
  rw [geom_sum₂_self, hq, zero_mul] at hres
  exact zero_ne_one hres
end PositivityTheory.HtPt.Teich
