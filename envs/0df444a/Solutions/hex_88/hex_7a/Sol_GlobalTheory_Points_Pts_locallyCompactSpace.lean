-- Prove2me | solution 1 for GlobalTheory.Points.Pts.locallyCompactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:09.346633+00:00
-- url     : https://prove2.me/submissions/f9c3ca14-881f-43a6-9042-cdbd94726b93

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_08.hex_9c.Thm_GlobalTheory_Points_exists_isClosedEmbedding_of_affine
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_Points_mem_range_map_fromSpec
import Theorems.hex_fe.hex_d0.Thm_GlobalTheory_Points_PtsOver_isOpenEmbedding_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}
namespace GlobalTheory.Points
namespace Pts
theorem _root_.solution [T1Space C] [LocallyCompactSpace C] (p : X ⟶ Sp C) [LocallyOfFiniteType p] :
    LocallyCompactSpace (Pts p) := by
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_le x.1 (le_preimage_top _)
  obtain ⟨y, rfl⟩ := mem_range_map_fromSpec p _ hU x ((le_preimage_iff _ _).1 hx)
  obtain ⟨m, c, hc⟩ := exists_isClosedEmbedding_of_affine (hU.fromSpec ≫ p)
  have := hc.locallyCompactSpace
  have he := PtsOver.isOpenEmbedding_map (p := hU.fromSpec ≫ p) hU.fromSpec rfl (𝟙 (Sp C))
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (he.continuous.continuousAt.preimage_mem_nhds hn)
  exact ⟨_, he.isOpenMap.image_mem_nhds hK, Set.image_subset_iff.2 hKn, hKc.image he.continuous⟩
end Pts
end GlobalTheory.Points
