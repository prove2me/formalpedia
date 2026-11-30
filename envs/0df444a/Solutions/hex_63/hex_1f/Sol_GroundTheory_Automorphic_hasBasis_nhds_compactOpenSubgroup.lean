-- Prove2me | solution 1 for GroundTheory.Automorphic.hasBasis_nhds_compactOpenSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:29.625+00:00
-- url     : https://prove2.me/submissions/95775919-d412-4ad0-865f-72c1fda05c24

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Theorems.hex_0c.hex_2f.Thm_GroundTheory_Automorphic_hasBasis_nhds_one_compactOpenSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology MeasureTheory
open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
namespace GroundTheory.Automorphic
theorem _root_.solution (g : G) :
    (𝓝 g).HasBasis (fun K : OpenSubgroup G => IsCompact (K : Set G))
      (fun K => g • (K : Set G)) := by
  rw [← map_mul_left_nhds_one g]
  convert (hasBasis_nhds_one_compactOpenSubgroup (G := G)).map (g * ·) using 2 with K
  ext x
  simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_image]
end GroundTheory.Automorphic
