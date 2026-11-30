-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.chart_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:44:35.538307+00:00
-- url     : https://prove2.me/submissions/306c2be7-cda8-4561-b1af-520da02b4e1b

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Theorems.hex_7d.hex_6d.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chartHom_of_mem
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
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (j k : Fin (n + 1)) {t : ℕ} {a : MvPolynomial (Fin (n + 1)) A}
    (ha : a ∈ grading A n (t • 1)) :
    (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_right j k)).op
        (Proj.awayToSection (grading A n) (X j) (Away.mk (grading A n) (X_mem j) t a ha)) *
      (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_left j k)).op
        (chartHom k (X j)) ^ t =
    (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_left j k)).op (chartHom k a) := by
  have ha' : a ∈ grading A n t := by rwa [smul_eq_mul, mul_one] at ha
  rw [chartHom_of_mem k (X_mem j), chartHom_of_mem k ha']
  have e1 : Proj.awayToSection (grading A n) (X k * X j)
      (awayMap (grading A n) (X_mem k) (show X k * X j = X j * X k from mul_comm _ _)
        (Away.mk (grading A n) (X_mem j) t a ha)) =
      (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_right j k)).op
        (Proj.awayToSection (grading A n) (X j) (Away.mk (grading A n) (X_mem j) t a ha)) := by
    have := congr($(Proj.awayMap_awayToSection (grading A n) (X_mem k)
      (show X k * X j = X j * X k from mul_comm _ _)) (Away.mk (grading A n) (X_mem j) t a ha))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this
  have e2 : ∀ y, Proj.awayToSection (grading A n) (X k * X j)
      (awayMap (grading A n) (X_mem j) (show X k * X j = X k * X j from rfl) y) =
      (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_left j k)).op
        (Proj.awayToSection (grading A n) (X k) y) := fun y => by
    have := congr($(Proj.awayMap_awayToSection (grading A n) (X_mem j)
      (show X k * X j = X k * X j from rfl)) y)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this
  rw [← e1, ← e2, ← e2, ← map_pow, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, awayMap_mk,
    Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one, one_mul]
  ring
end GroundTheory.Arith.SchemeCoh.ProjSpace
