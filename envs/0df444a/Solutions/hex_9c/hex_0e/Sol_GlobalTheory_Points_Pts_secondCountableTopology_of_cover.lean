-- Prove2me | solution 1 for GlobalTheory.Points.Pts.secondCountableTopology_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:39.20732+00:00
-- url     : https://prove2.me/submissions/2f3ea437-2669-4f58-9b51-25f58f8cae5a

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_08.hex_9c.Thm_GlobalTheory_Points_exists_isClosedEmbedding_of_affine
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_Points_mem_range_map_fromSpec
import Theorems.hex_fe.hex_d0.Thm_GlobalTheory_Points_PtsOver_isOpenEmbedding_map
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution [T1Space C] [SecondCountableTopology C] (p : X ⟶ Sp C)
    [LocallyOfFiniteType p] {ι : Type*} [Countable ι] {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i))
    (hc : iSup U = ⊤) : SecondCountableTopology (Pts p) := by
  have he := fun i => PtsOver.isOpenEmbedding_map (p := (hU i).fromSpec ≫ p) (hU i).fromSpec rfl (𝟙 (Sp C))
  have : ∀ i, SecondCountableTopology
      (Set.range (PtsOver.map (p := (hU i).fromSpec ≫ p) (hU i).fromSpec rfl (𝟙 (Sp C)))) := fun i => by
    obtain ⟨m, c, hc⟩ := exists_isClosedEmbedding_of_affine ((hU i).fromSpec ≫ p)
    have := hc.isEmbedding.secondCountableTopology
    exact (he i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun i => (he i).isOpen_range) ?_
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := exists_le_preimage_of_iSup_eq_top x.1 hc
  exact Set.mem_iUnion.2 ⟨i, mem_range_map_fromSpec p _ (hU i) x ((le_preimage_iff _ _).1 hi)⟩
end Pts
end GlobalTheory.Points
