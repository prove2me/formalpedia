-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.eq_fromOfGlobalSections_of_preimage_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:34.484397+00:00
-- url     : https://prove2.me/submissions/17c51cf5-8fb2-430a-8ae9-ba6989ddd15f

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Theorems.hex_92.hex_b5.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_corr_apply
import Theorems.hex_b2.hex_af.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjHom___appTop_eq_e141bdee5fbd
import Theorems.hex_4c.hex_96.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_basicOpen_chartHom_X
import Theorems.hex_6f.hex_01.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chart_identity
import Theorems.hex_74.hex_f2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_map_mul_pow_eq
import Theorems.hex_36.hex_ee.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_basicOpen_X
import Theorems.hex_d6.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_eq_fromOfGlobalSections
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {O : Scheme.{u}} (q : O ⟶ projectiveSpace A n)
    (k : Fin (n + 1)) (hq : q ⁻¹ᵁ Proj.basicOpen (grading A n) (X k) = ⊤) :
    q = Proj.fromOfGlobalSections (grading A n) ((q.appLE _ ⊤ hq.ge).hom.comp (chartHom k))
      (map_irrelevant_eq_top _ k (by
        rw [RingHom.comp_apply, chartHom_X_self, map_one]
        exact isUnit_one)) := by
  set f := (q.appLE _ ⊤ hq.ge).hom.comp (chartHom k)
  have hpre : ∀ j, q ⁻¹ᵁ Proj.basicOpen (grading A n) (X j) = O.basicOpen (f (X j)) := fun j => by
    rw [RingHom.comp_apply, Scheme.basicOpen_appLE, basicOpen_chartHom_X, Scheme.Hom.preimage_inf,
      hq, top_inf_eq, top_inf_eq]
  refine ProjHom.eq_fromOfGlobalSections f _ (fun j => X j) (fun _ => 1)
    (fun _ => one_pos) (fun j => X_mem j) iSup_basicOpen_X q hpre fun j t a ha => ?_
  have hW : O.basicOpen (f (X j)) ≤ q ⁻¹ᵁ Proj.basicOpen (grading A n) (X k * X j) := by
    rw [Proj.basicOpen_mul, Scheme.Hom.preimage_inf, hq, top_inf_eq, hpre]
  have hk : ∀ z, O.presheaf.map (homOfLE le_top).op (f z) =
      q.appLE _ (O.basicOpen (f (X j))) (hW.trans (q.preimage_mono (basicOpen_mul_le_left j k)))
        (chartHom k z) := fun z => by
    change O.presheaf.map _ (q.appLE _ ⊤ hq.ge (chartHom k z)) = _
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  have hk' : ∀ z, q.appLE _ (O.basicOpen (f (X j))) (hW.trans (q.preimage_mono (basicOpen_mul_le_left j k))) z =
      q.appLE _ (O.basicOpen (f (X j))) hW ((projectiveSpace A n).presheaf.map
        (homOfLE (basicOpen_mul_le_left j k)).op z) := fun z => by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
  have hj' : ∀ (h : O.basicOpen (f (X j)) ≤ q ⁻¹ᵁ Proj.basicOpen (grading A n) (X j)) z, q.appLE _ (O.basicOpen (f (X j))) h z =
      q.appLE _ (O.basicOpen (f (X j))) hW ((projectiveSpace A n).presheaf.map
        (homOfLE (basicOpen_mul_le_right j k)).op z) := fun h z => by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
  rw [ProjHom.corr_apply, ProjHom.ι_appTop_eq, ProjHom.ι_appTop_eq, hk, hk, hk', hk', hj']
  exact map_mul_pow_eq _ t (map_mul_pow_eq _ t (chart_identity j k ha))
end GroundTheory.Arith.SchemeCoh.ProjSpace
