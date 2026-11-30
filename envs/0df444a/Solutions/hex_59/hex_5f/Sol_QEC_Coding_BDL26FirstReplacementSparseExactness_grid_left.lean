-- Prove2me | solution 1 for QEC.Coding.BDL26FirstReplacementSparseExactness.grid_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T08:30:21.918278+00:00
-- url     : https://prove2.me/submissions/b51bb6ec-78b8-4a24-bbc2-6571b94e1070

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_86.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_BottomLocalFirstMinWeightComparison
import Theorems.hex_6f.hex_ef.Thm_QEC_Coding_BDL26FirstReplacementSparseExactness_shared_edge
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FirstReplacementSparseExactness
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open scoped Classical BigOperators
namespace QEC.Coding.BDL26FirstReplacementSparseExactness
theorem _root_.solution (S : OddScale) (large : 16 ≤ S.half) (k : Fin 15) (b : Fin 2) :
    grid S large k b 0=grid S large k 0 0 := by
  have height_eq : height S large k =
      (⟨(sliceIndex S large k).val+1, by
        have := (sliceIndex S large k).isLt; omega⟩ : Fin (S.half+1)) := by
    apply Fin.ext
    rfl
  unfold grid
  apply congrArg (fun v : SubdivisionVertex Seed center S =>
    (⟨center,(0,v)⟩ : RX0 Seed S))
  rw [height_eq]
  exact (subdivisionGridVertex_edgeInterior_xq1 Seed center S (oldFace b)
    (sliceIndex S large k)).trans
      ((congrArg (fun e : XStarEdge Seed center =>
        (Sum.inr (Sum.inl (e,sliceIndex S large k)) : SubdivisionVertex Seed center S))
        (shared_edge b)).trans
          (subdivisionGridVertex_edgeInterior_xq1 Seed center S (oldFace 0)
            (sliceIndex S large k)).symm)
end QEC.Coding.BDL26FirstReplacementSparseExactness
