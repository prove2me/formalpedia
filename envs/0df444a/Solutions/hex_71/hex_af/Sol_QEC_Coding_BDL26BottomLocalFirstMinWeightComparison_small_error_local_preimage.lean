-- Prove2me | solution 1 for QEC.Coding.BDL26BottomLocalFirstMinWeightComparison.small_error_local_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T12:12:28.640839+00:00
-- url     : https://prove2.me/submissions/21a7c31d-9d2d-4a45-ba93-8bd2fe5a1416

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_86.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_BottomLocalFirstMinWeightComparison
import Theorems.hex_60.hex_4d.Thm_QEC_Coding_BDL26BottomLocalFirstMinWeightComparison_rho_weight_le
import Theorems.hex_3d.hex_62.Thm_QEC_Coding_BDL26BottomLocalFirstMinWeightComparison_rho_local_weight_le_one
import Theorems.hex_e8.hex_a9.Thm_QEC_Coding_BDL26BottomLocalFirstMinWeightComparison_boundary_of_closed_small_rho
import Theorems.hex_da.hex_64.Thm_QEC_Coding_BDL26LevelTwoDistance_sameSyndrome_add_cocycle
import Theorems.hex_b8.hex_d8.Thm_QEC_Coding_HammingWeight_add_le
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_82.hex_44.Thm_QEC_Semantics_QuditSubsystem_ScalarCompression_sum


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BottomLocalFirstMinWeightComparison
open BDL26FiniteTannerSquare BDL26FiniteAlternatingCore BDL26DecodingGraph
open BDL26TannerLocalRegularity BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open BDL26ReplacementCochainMaps BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26LevelTwoDecoder
open scoped BigOperators
namespace QEC.Coding.BDL26BottomLocalFirstMinWeightComparison
theorem _root_.solution (S : OddScale) (large : 16 ≤ S.half)
    (e c : Error S) (small : HammingWeight e ≤ 7) (hlocal : levelTwoLocalError S c)
    (same : tannerCoboundary1 (P2 S) c = tannerCoboundary1 (P2 S) e) :
    e+c ∈ LinearMap.range (tannerCoboundary0 (P2 S)) := by
  apply boundary_of_closed_small_rho S large (e+c)
    (sameSyndrome_add_cocycle S e c same.symm)
  have he := rho_weight_le S e
  have hc := rho_local_weight_le_one S c hlocal
  have ha := HammingWeight_add_le (rho S e) (rho S c)
  have sum : rho S (e+c)=rho S e+rho S c := (rho S).map_add e c
  have residualWeight : HammingWeight (rho S (e+c)) ≤ 8 := by
    rw [sum]
    omega
  omega
end QEC.Coding.BDL26BottomLocalFirstMinWeightComparison
