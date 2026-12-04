-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:12:06.06135+00:00
-- url     : https://prove2.me/submissions/4c0315b5-d1f4-4791-9a18-9c6419b8b343

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_53.hex_04.Thm_GlobalTheory_Points_PtsOver_isClosedEmbedding_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
variable {F : Type} [NormedField F] {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution [ProperSpace F] {p : X ⟶ Sp R} (hp : IsProjOver p) (s : Sp F ⟶ Sp R) :
    CompactSpace (PtsOver p s) := by
  obtain ⟨c, rfl⟩ := Spec.map_surjective s
  obtain ⟨N, i, _, hi⟩ := hp
  have := compactSpace_pSpace c.hom N
  exact (PtsOver.isClosedEmbedding_map i hi (spMap c.hom)).compactSpace
end PtsOver
end GlobalTheory.Points
