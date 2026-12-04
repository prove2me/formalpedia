-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.isPullback_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:35:36.702449+00:00
-- url     : https://prove2.me/submissions/17b115c3-6b0d-4e89-addd-dd8fa841ec64

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_cb.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChange
import Theorems.hex_4e.hex_42.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isPushout_chart
import Theorems.hex_8b.hex_ea.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjSpace_away__toSpecBase_03f8e91fffce
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_of_iso
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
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
variable (A B n)
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution :
    IsPullback (baseChangeMap A B n) (toSpecBase B n) (toSpecBase A n)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (stdAffineCover A n).openCover fun j => ?_
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom (Away.map (gradedMap A B n) (X j))))
      (Proj.awayι (grading B n) (gradedMap A B n (X j)) ((gradedMap A B n).2 (X_mem j)) Nat.one_pos)
      (Proj.awayι (grading A n) (X j : MvPolynomial (Fin (n + 1)) A) (X_mem j) Nat.one_pos)
      (baseChangeMap A B n) :=
    IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map _ _ _ _ _)
      (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι]; rfl)
  have hS := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chart (A := A) (B := B) (n := n) j)
  refine hS.flip.of_iso hQ.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom]
    exact (hQ.flip.isoPullback_hom_snd).symm
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = hQ.flip.isoPullback.hom ≫ pullback.fst _ _ ≫ toSpecBase B n
    rw [hQ.flip.isoPullback_hom_fst_assoc, awayι_toSpecBase]
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (awayι_toSpecBase A (X_mem j) Nat.one_pos).symm
  · simp
end GroundTheory.Arith.SchemeCoh.ProjSpace
