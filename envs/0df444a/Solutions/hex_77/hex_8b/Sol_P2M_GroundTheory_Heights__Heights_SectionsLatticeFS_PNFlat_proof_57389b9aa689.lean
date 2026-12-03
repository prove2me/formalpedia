-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PNFlat_proof_57389b9aa689
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:41:43.140073+00:00
-- url     : https://prove2.me/submissions/c69be2fe-d777-41ad-ba37-7320e31b1d15

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat
import Theorems.hex_1a.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory GroundTheory.Arith.SchemeCoh MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace PNFlat
theorem _root_.solution : PNFlat.Statement.{u} := by
  intro A _ N
  change Flat (𝟙 _ ≫ ProjSpace.toSpecBase A N)
  rw [Category.id_comp]
  have : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top _ (ProjSpace.iSup_stdOpen (A := A) (n := N))).mpr
    fun j => ?_
  change Flat ((Proj.basicOpen (ProjSpace.grading A N) (X j)).ι ≫ ProjSpace.toSpecBase A N)
  have e : (Proj.basicOpen (ProjSpace.grading A N) (X j)).ι =
      (Proj.basicOpenIsoSpec (ProjSpace.grading A N) (X j) (ProjSpace.X_mem j) one_pos).hom ≫
        Proj.awayι (ProjSpace.grading A N) (X j) (ProjSpace.X_mem j) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have h : Flat (Proj.awayι (ProjSpace.grading A N) (X j) (ProjSpace.X_mem j) one_pos ≫
      ProjSpace.toSpecBase A N) := by
    rw [ProjSpace.toSpecBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, Flat.SpecMap_iff]
    exact flat_chart_structureMap A N j
  rw [e, Category.assoc]
  infer_instance
end PNFlat
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
