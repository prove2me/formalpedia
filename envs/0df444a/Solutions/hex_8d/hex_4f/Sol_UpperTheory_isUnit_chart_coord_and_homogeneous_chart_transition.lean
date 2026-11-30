-- Prove2me | solution 1 for UpperTheory.isUnit_chart_coord_and_homogeneous_chart_transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:02.756131+00:00
-- url     : https://prove2.me/submissions/9a48e77a-7779-4858-953a-de2a6c38371e

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_fd.hex_97.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsUnitChartCoordAndHomogeneousChartTransition
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_7d.hex_6d.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chartHom_of_mem
import Theorems.hex_6f.hex_01.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chart_identity
import Theorems.hex_74.hex_f2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_map_mul_pow_eq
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
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


section
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem projective_chart_overlap {R : Type} [CommRing R] {N : ℕ} {W : Scheme.{0}} (h : W ⟶ PSpace R N)
    (O : W.Opens) (a b : Fin (N + 1))
    (ha : O ≤ h ⁻¹ᵁ Proj.basicOpen (grading R N) (X a))
    (hb : O ≤ h ⁻¹ᵁ Proj.basicOpen (grading R N) (X b))
    (n : ℕ) (F : MvPolynomial (Fin (N + 1)) R) (hF : F ∈ grading R N (n • 1)) :
    h.appLE _ O ha (chartHom a F) *
        h.appLE _ O hb (chartHom b (X a : MvPolynomial (Fin (N + 1)) R)) ^ n =
      h.appLE _ O hb (chartHom b F) := by
  have hO : O ≤ h ⁻¹ᵁ Proj.basicOpen (grading R N) (X b * X a) := by
    rw [Proj.basicOpen_mul]
    exact fun x hx => ⟨hb hx, ha hx⟩
  have e1 : h.appLE _ O ha =
      (PSpace R N).presheaf.map (homOfLE (basicOpen_mul_le_right a b)).op ≫ h.appLE _ O hO :=
    (Scheme.Hom.map_appLE h hO _).symm
  have e2 : h.appLE _ O hb =
      (PSpace R N).presheaf.map (homOfLE (basicOpen_mul_le_left a b)).op ≫ h.appLE _ O hO :=
    (Scheme.Hom.map_appLE h hO _).symm
  have hF' : F ∈ grading R N n := by simpa using hF
  rw [e1, e2]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [chartHom_of_mem a hF']
  exact map_mul_pow_eq _ _ (chart_identity a b hF)
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace UpperTheory
theorem _root_.solution :
    ∀ {R : Type} [CommRing R] {N : ℕ} {W : Scheme.{0}} (h : W ⟶ PSpace R N) (O : W.Opens) (a b : Fin (N + 1))
        (ha : O ≤ h ⁻¹ᵁ Proj.basicOpen (grading R N) (X a)) (hb : O ≤ h ⁻¹ᵁ Proj.basicOpen (grading R N) (X b)),
        IsUnit (h.appLE _ O hb (chartHom b (X a : MvPolynomial (Fin (N + 1)) R))) ∧
        ∀ (n : ℕ) (F : MvPolynomial (Fin (N + 1)) R), F.IsHomogeneous n →
          h.appLE _ O ha (chartHom a F) * h.appLE _ O hb (chartHom b (X a : MvPolynomial (Fin (N + 1)) R)) ^ n =
            h.appLE _ O hb (chartHom b F) := by
  intro R _ N W h O a b ha hb
  refine ⟨?_, fun n F hF => projective_chart_overlap h O a b ha hb n F ?_⟩
  · have key := projective_chart_overlap h O a b ha hb 1 (X b) (by simpa using X_mem b)
    rw [pow_one, chartHom_X_self, map_one] at key
    exact IsUnit.of_mul_eq_one_right _ key
  · have : F ∈ grading R N n := hF
    simpa using this
end UpperTheory
