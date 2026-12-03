-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T20:05:52.361169+00:00
-- url     : https://prove2.me/submissions/f2a3e9f4-0322-4233-a9b3-e95e9638f388

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
import Definitions.hex_6d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeChartMonomialNeZeroMore
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_ab.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsFormOfMemChartRing
import Definitions.hex_cf.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousAeval
import Definitions.hex_b3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LocalChangeOfVectorSpace
import Theorems.hex_47.hex_57.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_sectionVal_ne_zero_80141eb069f1
import Theorems.hex_6c.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_toFun_eq_symm_sectionVal_49a6af075d53


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
theorem _root_.solution {P : ArithVariety n} {a : ι → ℤ} (e : IntegralSection P a)
    (he : e.num ∉ P.ideal) : e.toFun ≠ 0 := by
  rw [toFun_eq_symm_sectionVal, Ne, map_eq_zero_iff _ (funFieldEquiv P).symm.injective]
  exact sectionVal_ne_zero e he
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
