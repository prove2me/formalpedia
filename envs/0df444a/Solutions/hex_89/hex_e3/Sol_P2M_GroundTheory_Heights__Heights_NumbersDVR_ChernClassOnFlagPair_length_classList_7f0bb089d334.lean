-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_length_classList_7f0bb089d334
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:51:18.041861+00:00
-- url     : https://prove2.me/submissions/20bcd01f-c41f-4caf-bbbf-9538e31dfbba

import Mathlib
import Definitions.hex_56.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Inhabit
import Definitions.hex_e7.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTer
import Definitions.hex_a7.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerFurther
import Definitions.hex_3a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitBis
import Definitions.hex_df.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitAlt
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitFurther
import Definitions.hex_91.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTer
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_0c.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinCkOnFlagPair
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx ptCoord)
open GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair
namespace GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair
theorem _root_.solution {K σ : Type*} (cls : σ → K → ℤ) (μ : σ →₀ ℕ) :
    (classList cls μ).length = μ.degree := by
  simp [classList, Finsupp.card_toMultiset, Finsupp.sum]
  rfl
end GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair
