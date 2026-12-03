-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PairCocycle_proof_17efe15c2763
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T04:53:31.414152+00:00
-- url     : https://prove2.me/submissions/7dcb1684-5041-46ba-bd19-5f7208a0a1a4

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorsCommute
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Theorems.hex_bc.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_sameGenericFibre_symm_800ac994e054
import Theorems.hex_a9.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isFlagPair_refl_eac4f8848e7e
import Theorems.hex_79.hex_74.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_one_416172109cbf
import Theorems.hex_6a.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cocycle_b5ab72491309
import Theorems.hex_da.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_psum_537ba6a9a7c8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace PairCocycle
theorem _root_.solution (hFI : FlagIndependence.Statement)
    (hC2 : VerticalDivisorsCommute.Statement.{0}) (h3 : IntNumAddFirst.Statement.{0}) :
    PairCocycle.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hP N E _ _ B B' B'' hS hS' w w' w'' x x' x'' f g f' g'
    f'' g'' hp₁ hp₂ hp₃ k Gs Gs' Gs'' hG hG' hG'' Q hQ
  refine ⟨pairNum_cocycle hFI hC2 h3 hϖ hP hS hS' hp₁ hp₂ hp₃ hG hG' hG'' hQ,
    fun fr gr Gr hpr hGr => ?_⟩
  have : (pointIdeal O y).IsPrime := hP.multiProj.isPrime
  have h := pairNum_cocycle hFI hC2 h3 hϖ hP hS (sameGenericFibre_symm hS) hp₁ hpr
    (isFlagPair_refl hp₁.flag) hG hGr (isPairExpansion_psum N k) hQ
  rw [pairNum_one] at h
  linarith
end PairCocycle
end GroundTheory.Heights₂.Heights.NumbersDVR
