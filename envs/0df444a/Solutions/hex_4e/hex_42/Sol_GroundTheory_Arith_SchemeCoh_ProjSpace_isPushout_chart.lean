-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.isPushout_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:37:43.897864+00:00
-- url     : https://prove2.me/submissions/f8663ac7-0079-4947-bf2d-f40c3d8d36c7

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_cb.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChange
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_chartAlgebraMap
import Theorems.hex_95.hex_9b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_symm
import Theorems.hex_94.hex_07.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chartEquiv_symm_apply
import Theorems.hex_f2.hex_cc.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_polyToChart_C
import Theorems.hex_ba.hex_14.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_map_polyToChart_apply
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_of_iso
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)
variable {A B n}
attribute [local instance] MvPolynomial.algebraMvPolynomial
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (j : Fin (n + 1)) :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (chartAlgebraMap A (X j)))
      (CommRingCat.ofHom (chartAlgebraMap B (gradedMap A B n (X j))))
      (CommRingCat.ofHom (Away.map (gradedMap A B n) (X j))) := by
  have h0 := CommRingCat.isPushout_of_isPushout A B (MvPolynomial {i // i ≠ j} A)
    (MvPolynomial {i // i ≠ j} B)
  refine h0.of_iso (Iso.refl _) (Iso.refl _) (chartEquiv A j).symm.toCommRingCatIso
    ((chartEquiv B j).symm.trans (awayCongr B n (gradedMap_X A B n j)).symm).toCommRingCatIso
    ?_ ?_ ?_ ?_
  · ext x
    rfl
  · ext x
    simp [chartEquiv_symm_apply, polyToChart_C]
  · ext x
    simp [chartEquiv_symm_apply, polyToChart_C, awayCongr_symm, awayCongr_chartAlgebraMap]
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro x <;>
      simp [chartEquiv_symm_apply, map_polyToChart_apply]
end GroundTheory.Arith.SchemeCoh.ProjSpace
