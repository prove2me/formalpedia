-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShortTriv.isUnit_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:44.991784+00:00
-- url     : https://prove2.me/submissions/14e99cb3-ada5-4aa3-813a-e1bb96e7e93d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_d0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslateMulOfCoprimeOrders
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_87.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecompositionStatement
import Definitions.hex_19.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnitsStatement
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShortTriv
variable (T : CDVR)
namespace GlobalTheory.PlaceInt.ShortTriv
theorem _root_.solution {m ℓ : ℕ} (hc : Nat.Coprime m ℓ) (hl : ¬ IsUnit (ℓ : T.V)) : IsUnit (m : T.V) := by
  by_contra h
  have h1 : ((m : ℕ) : T.V) ∈ IsLocalRing.maximalIdeal T.V := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : ((ℓ : ℕ) : T.V) ∈ IsLocalRing.maximalIdeal T.V := (IsLocalRing.mem_maximalIdeal _).2 hl
  have key : ((Nat.gcd m ℓ : ℤ) : T.V) =
      ((m : ℤ) : T.V) * (Nat.gcdA m ℓ : T.V) + ((ℓ : ℤ) : T.V) * (Nat.gcdB m ℓ : T.V) := by
    rw [Nat.gcd_eq_gcd_ab]; push_cast; ring
  rw [Nat.Coprime.gcd_eq_one hc] at key
  push_cast at key
  have h3 : (1 : T.V) ∈ IsLocalRing.maximalIdeal T.V := by
    rw [key]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)
  exact (IsLocalRing.maximalIdeal T.V).ne_top_iff_one.1 (IsLocalRing.maximalIdeal.isMaximal T.V).ne_top h3
end GlobalTheory.PlaceInt.ShortTriv
