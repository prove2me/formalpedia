-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lintegral_eq_tsum_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:55:04.37397+00:00
-- url     : https://prove2.me/submissions/b89da1f3-f53c-41bb-8b54-50886c3dc4d1

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_56.hex_31.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_tile
import Theorems.hex_ed.hex_3c.Thm_GroundTheory_Automorphic_GodementJacquet_pairwise_disjoint_tile
import Theorems.hex_c7.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_iUnion_tile
import Theorems.hex_c0.hex_0b.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_mem_tile_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero m] (μ : Measure (GL (Fin m) F)) [μ.IsMulLeftInvariant]
    (f : GL (Fin m) F → ℝ≥0∞) :
    ∫⁻ g, f g ∂μ = ∑' j : ℤ, ∫⁻ g in tile F m 0, f (centralUnif F m ^ j * g) ∂μ := by
  rw [← setLIntegral_univ, ← iUnion_tile, lintegral_iUnion measurableSet_tile pairwise_disjoint_tile]
  refine tsum_congr fun j => ?_
  rw [← lintegral_indicator (measurableSet_tile j), ← lintegral_indicator (measurableSet_tile 0),
    ← lintegral_mul_left_eq_self _ (centralUnif F m ^ j)]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ tile F m 0
  · rw [Set.indicator_of_mem ((centralUnif_zpow_mul_mem_tile_iff j g).2 hg),
      Set.indicator_of_mem hg]
  · rw [Set.indicator_of_notMem (mt (centralUnif_zpow_mul_mem_tile_iff j g).1 hg),
      Set.indicator_of_notMem hg]
end GroundTheory.Automorphic.GodementJacquet
