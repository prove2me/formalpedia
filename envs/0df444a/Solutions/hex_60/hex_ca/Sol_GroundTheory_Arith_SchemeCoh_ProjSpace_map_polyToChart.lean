-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.map_polyToChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:08.330768+00:00
-- url     : https://prove2.me/submissions/a3f50af4-c857-40a4-93c2-a07d14c8fa88

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_cb.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChange
import Theorems.hex_e0.hex_6c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_mk
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_chartAlgebraMap
import Theorems.hex_57.hex_5a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_map_chartAlgebraMap
import Theorems.hex_95.hex_9b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_symm
import Theorems.hex_f2.hex_cc.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_polyToChart_C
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
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (j : Fin (n + 1)) :
    (Away.map (gradedMap A B n) (X j)).comp (polyToChart A j) =
      ((awayCongr B n (gradedMap_X A B n j)).symm.toRingHom.comp (polyToChart B j)).comp
        (MvPolynomial.map (algebraMap A B)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, map_C, polyToChart_C, map_chartAlgebraMap,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, awayCongr_symm, awayCongr_chartAlgebraMap]
  · intro k
    simp only [RingHom.comp_apply, map_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      awayCongr_symm, polyToChart, coe_eval₂Hom, eval₂_X, coordinate, Away.map_mk]
    rw [awayCongr_mk B n _ (X_mem j) (by rw [gradedMap_X]; exact X_mem j)]
    apply HomogeneousLocalization.val_injective
    simp [Away.val_mk]
end GroundTheory.Arith.SchemeCoh.ProjSpace
