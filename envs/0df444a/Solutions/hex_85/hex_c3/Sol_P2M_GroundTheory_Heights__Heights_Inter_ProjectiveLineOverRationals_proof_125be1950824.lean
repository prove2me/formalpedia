-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ProjectiveLineOverRationals_proof_125be1950824
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:28.041705+00:00
-- url     : https://prove2.me/submissions/7025f0ea-fcf5-4f49-b67d-739b7ea2d14c

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_87.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comap_extC_2984c1ec4fc9
import Theorems.hex_94.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
import Theorems.hex_27.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25
import Theorems.hex_73.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
import Theorems.hex_f4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isLocSmooth_anti_7972bfb953ca
import Theorems.hex_b4.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999
import Theorems.hex_6f.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
import Theorems.hex_dc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
namespace GroundTheory.Heights₂.Heights.Inter
namespace ProjectiveLineOverRationals
theorem _root_.solution (hPL1 : PoincareLelongAlt.Statement) (hBCM : BCMult.Statement) : ProjectiveLineOverRationals.Statement := by
  intro K _ _ ι _ P0 e L A s v hP hResZ hResW hL hA hAs hv
  obtain ⟨a, hAa, hs, hsP⟩ := hAs
  have := hP.1.isPrime
  have hM : (extC P0).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hZ : ∀ Z ∈ (extC P0).minimalPrimes,
      zInt Z (e + 1) (Fin.cons v fun j => logH (L j)) (secNorm A (sC s)) =
        (∑ᶠ Wa ∈ comps Z (sC s), (NumbersDVR.divCycle Z (sC s) Wa : ℝ) *
          zInt Wa e (fun j => logH (L j)) v) -
          zInt Z (e + 1) (Fin.cons (logH A) fun j => logH (L j)) v := by
    intro Z hZ
    exact hPL1 K ι Z e L A (sC s) v (isProjVar_of_mem_minimalPrimes hP hZ) (hResZ Z hZ)
      (fun Wa hWa => hResW _ (comps_descend hP hsP hZ hWa).1 Wa (comps_descend hP hsP hZ hWa).2)
      (fun j => isLocSmooth_anti hZ.1.2 (hL j)) (isLocSmooth_anti hZ.1.2 hA)
      ⟨a, hAa, isMultiHomog_sC hs, sC_not_mem (comap_extC hZ) hsP⟩ (isSmoothFn_anti hZ.1.2 hv)
  unfold zIntQ
  rw [finsum_mem_congr rfl hZ, finsum_mem_sub_distrib _ _ hM,
    sum_components hP hsP (fun W hW Wa hWa => hBCM K ι P0 e s a W Wa hP hs hsP hW hWa)
      (fun Wa => zInt Wa e (fun j => logH (L j)) v)]
end ProjectiveLineOverRationals
end GroundTheory.Heights₂.Heights.Inter
