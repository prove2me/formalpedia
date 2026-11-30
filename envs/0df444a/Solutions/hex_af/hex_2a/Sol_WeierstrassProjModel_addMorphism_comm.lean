-- Prove2me | solution 1 for WeierstrassProjModel.addMorphism_comm
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:13.822295+00:00
-- url     : https://prove2.me/submissions/047a467b-97a5-517c-8a79-bf403cf664ac

import Definitions.hex_f7.hex_df.Def_WeierstrassCurve_ProjModel
import Definitions.hex_a3.hex_db.Def_WeierstrassCurve_ProjModel_AddFormulas
import Definitions.hex_b5.hex_3f.Def_WeierstrassCurve_ProjModel_GroupLawVocabulary
import Theorems.hex_72.hex_9c.Thm_WeierstrassProjModel_exists_pointEval
import Theorems.hex_82.hex_c3.Thm_WeierstrassProjModel_addMorphism_over
import Theorems.hex_19.hex_1d.Thm_WeierstrassProjModel_kw_a2_map_mul_of_delta_ne_zero
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_WeierstrassProjModel_addMorphism_comm

set_option Elab.async false

section MEGA_prelude2_comm_lean

end MEGA_prelude2_comm_lean

section MEGA_DensityKit_lean

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WeierstrassProjModel
p2m_export "WeierstrassProjModel" "ext_of_isSchemeTheoreticallyDominant_of_isSeparated projModelHomogeneousIdealCR projModelGradingCR projModelCR projModelStrCR kw_pbac_awayAlgebra KwLRSixUCoverage KwLRPerChartCompat projModelAffineOpenCoverCR KwLROuterCompat kw_lrAddMorphism kw_lrAptb_tF kw_lrApt_WF kw_lrApt_chartEval exists_pointEval addMorphism_over kw_a2_map_mul_of_delta_ne_zero"
namespace Density
p2m_open "WeierstrassProjModel"

universe u

section Integral

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{u}}

theorem isIntegral_of_smooth_of_geometricallyIntegral (q : X ⟶ Spec (CommRingCat.of R))
    [Smooth q] [GeometricallyIntegral q] : IsIntegral X :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q

theorem isIntegral_pullback₂ (q : X ⟶ Spec (CommRingCat.of R))
    [Smooth q] [GeometricallyIntegral q] : IsIntegral ↑(pullback q q) := by
  haveI : IsIntegral X := isIntegral_of_smooth_of_geometricallyIntegral q
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : GeometricallyIntegral (pullback.fst q q) :=
    MorphismProperty.pullback_fst _ _ ‹GeometricallyIntegral q›
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.fst q q)

end Integral

section GenericPoint

variable (X : Scheme.{u}) [IsIntegral X]

abbrev genericInclusion : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

theorem isDominant_genericInclusion : IsDominant (genericInclusion X) := by
  rw [isDominant_iff, DenseRange, Scheme.range_fromSpecStalk]
  refine Dense.mono (Set.singleton_subset_iff.mpr (specializes_refl _)) ?_
  exact dense_iff_closure_eq.mpr (genericPoint_spec X)

scoped instance isSchemeTheoreticallyDominant_genericInclusion :
    IsSchemeTheoreticallyDominant (genericInclusion X) := by
  haveI := isDominant_genericInclusion X
  exact IsSchemeTheoreticallyDominant.of_isDominant (genericInclusion X)

variable {X} {R : Type u} [CommRing R] (q : X ⟶ Spec (CommRingCat.of R))

abbrev functionFieldAlgebra : Algebra R X.functionField :=
  (Spec.preimage (genericInclusion X ≫ q)).hom.toAlgebra

theorem genericInclusion_comp :
    letI := functionFieldAlgebra q
    genericInclusion X ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R X.functionField)) := by
  letI := functionFieldAlgebra q
  show genericInclusion X ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R X.functionField))
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

end GenericPoint

end WeierstrassProjModel.Density
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel"

end
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end MEGA_DensityKit_lean
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section MEGA_DensityIdentities_lean

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace WeierstrassProjModel
p2m_export "WeierstrassProjModel" "ext_of_isSchemeTheoreticallyDominant_of_isSeparated projModelHomogeneousIdealCR projModelGradingCR projModelCR projModelStrCR kw_pbac_awayAlgebra KwLRSixUCoverage KwLRPerChartCompat projModelAffineOpenCoverCR KwLROuterCompat kw_lrAddMorphism kw_lrAptb_tF kw_lrApt_WF kw_lrApt_chartEval exists_pointEval addMorphism_over kw_a2_map_mul_of_delta_ne_zero"
namespace Density
p2m_open "WeierstrassProjModel"

universe u v

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of R))

section Points

variable (m : pullback q q ⟶ X) (hm : m ≫ q = pullback.fst q q ≫ q)

abbrev addPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x y : SchemeHomOver t q) :
    SchemeHomOver t q :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ m,
    by rw [Category.assoc, hm, pullback.lift_fst_assoc, x.2]⟩

variable (o : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) q)

variable (i : X ⟶ X) (hi : i ≫ q = q)

end Points
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section Triple

variable (m : pullback q q ⟶ X) (hm : m ≫ q = pullback.fst q q ≫ q)

end Triple
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section Identities

variable {q} [IsSeparated q] (m : pullback q q ⟶ X) (hm : m ≫ q = pullback.fst q q ≫ q)
  {P : Type v} [AddCommGroup P]

theorem swap_mul_eq_mul [IsIntegral ↑(pullback q q)] [Algebra R (pullback q q).functionField]
    (halg : genericInclusion (pullback q q) ≫ pullback.fst q q ≫ q
      = Spec.map (CommRingCat.ofHom (algebraMap R (pullback q q).functionField)))
    (e : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (pullback q q).functionField))) q → P)
    (he : Function.Injective e)
    (hmul : ∀ x y, e (addPt q m hm x y) = e x + e y) :
    pullback.lift (pullback.snd q q) (pullback.fst q q) pullback.condition.symm ≫ m = m := by
  let xj : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (pullback q q).functionField))) q :=
    ⟨genericInclusion (pullback q q) ≫ pullback.fst q q, by rw [Category.assoc]; exact halg⟩
  let yj : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (pullback q q).functionField))) q :=
    ⟨genericInclusion (pullback q q) ≫ pullback.snd q q,
      by rw [Category.assoc, ← pullback.condition]; exact halg⟩
  have key : addPt q m hm yj xj = addPt q m hm xj yj := he (by rw [hmul, hmul, add_comm])
  have hfacL : genericInclusion (pullback q q)
        ≫ pullback.lift (pullback.snd q q) (pullback.fst q q) pullback.condition.symm
      = pullback.lift yj.1 xj.1 (yj.2.trans xj.2.symm) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, yj]
    · simp only [Category.assoc, pullback.lift_snd, xj]
  have hfacR : genericInclusion (pullback q q) = pullback.lift xj.1 yj.1 (xj.2.trans yj.2.symm) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [pullback.lift_fst, xj]
    · simp only [pullback.lift_snd, yj]
  refine ext_of_isSchemeTheoreticallyDominant_of_isSeparated q ?_
    (genericInclusion (pullback q q)) ?_
  · rw [Category.assoc, hm, pullback.lift_fst_assoc]
    exact pullback.condition.symm
  · rw [← Category.assoc, hfacL]
    conv_rhs => rw [hfacR]
    exact congrArg Subtype.val key

end Identities
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section Yoneda

variable {q} (m : pullback q q ⟶ X) (hm : m ≫ q = pullback.fst q q ≫ q)
  (o : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) q)

end Yoneda
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end WeierstrassProjModel.Density
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end MEGA_DensityIdentities_lean
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section MEGA_EvalBridge

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel"

namespace WeierstrassProjModel
p2m_export "WeierstrassProjModel" "ext_of_isSchemeTheoreticallyDominant_of_isSeparated projModelHomogeneousIdealCR projModelGradingCR projModelCR projModelStrCR kw_pbac_awayAlgebra KwLRSixUCoverage KwLRPerChartCompat projModelAffineOpenCoverCR KwLROuterCompat kw_lrAddMorphism kw_lrAptb_tF kw_lrApt_WF kw_lrApt_chartEval exists_pointEval addMorphism_over kw_a2_map_mul_of_delta_ne_zero"
p2m_open "WeierstrassProjModel"

attribute [local instance] MvPolynomial.gradedAlgebra WeierstrassProjModel.kw_pbac_awayAlgebra

universe u

variable {R : Type u} [CommRing R]

theorem kw_lrAddMorphism_over (W : WeierstrassCurve R)
    (hcov : KwLRSixUCoverage W) (hcompat : KwLRPerChartCompat W) (houter : KwLROuterCompat W) :
    kw_lrAddMorphism W hcov hcompat houter ≫ projModelStrCR W.toProjective
      = pullback.fst (projModelStrCR W.toProjective) (projModelStrCR W.toProjective) ≫ projModelStrCR W.toProjective :=
  WeierstrassProjModel.addMorphism_over W hcov hcompat houter

variable (W : WeierstrassCurve R) (F : Type u) [Field F] [Algebra R F]

noncomputable def kw_ev_e (hΔF : algebraMap R F W.Δ ≠ 0) :
    SchemeHomOver (kw_lrAptb_tF (R := R) F) (projModelStrCR W.toProjective) → (kw_lrApt_WF W F).Point :=
  (WeierstrassProjModel.exists_pointEval W F hΔF).2.2.choose

theorem kw_ev_injective (hΔF : algebraMap R F W.Δ ≠ 0) : Function.Injective (kw_ev_e W F hΔF) :=
  (WeierstrassProjModel.exists_pointEval W F hΔF).2.2.choose_spec.1

theorem kw_ev_point (hΔF : algebraMap R F W.Δ ≠ 0) (x : SchemeHomOver (kw_lrAptb_tF (R := R) F) (projModelStrCR W.toProjective)) (i : Fin 3)
    (ψ : HomogeneousLocalization.Away (projModelGradingCR W.toProjective)
        (Ideal.Quotient.mk (projModelHomogeneousIdealCR W.toProjective).toIdeal
          (MvPolynomial.X i : MvPolynomial (Fin 3) R)) →ₐ[R] F)
    (hfac : x.1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projModelAffineOpenCoverCR R W.toProjective).openCover.f i) :
    (kw_ev_e W F hΔF x).point
      = (⟦kw_lrApt_chartEval W F i ψ⟧ : WeierstrassCurve.Projective.PointClass F) :=
  (WeierstrassProjModel.exists_pointEval W F hΔF).2.2.choose_spec.2 x i ψ hfac

theorem kw_ev_factor (hΔF : algebraMap R F W.Δ ≠ 0) (x : SchemeHomOver (kw_lrAptb_tF (R := R) F) (projModelStrCR W.toProjective)) :
    ∃ (i : Fin 3) (ψ : HomogeneousLocalization.Away (projModelGradingCR W.toProjective)
        (Ideal.Quotient.mk (projModelHomogeneousIdealCR W.toProjective).toIdeal
          (MvPolynomial.X i : MvPolynomial (Fin 3) R)) →ₐ[R] F),
      x.1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projModelAffineOpenCoverCR R W.toProjective).openCover.f i :=
  (WeierstrassProjModel.exists_pointEval W F hΔF).1 x

theorem kw_ev_rechart (hΔF : algebraMap R F W.Δ ≠ 0) (x : SchemeHomOver (kw_lrAptb_tF (R := R) F) (projModelStrCR W.toProjective)) (i : Fin 3)
    (ψ : HomogeneousLocalization.Away (projModelGradingCR W.toProjective)
        (Ideal.Quotient.mk (projModelHomogeneousIdealCR W.toProjective).toIdeal
          (MvPolynomial.X i : MvPolynomial (Fin 3) R)) →ₐ[R] F)
    (hfac : x.1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projModelAffineOpenCoverCR R W.toProjective).openCover.f i)
    (k : Fin 3) (hk : kw_lrApt_chartEval W F i ψ k ≠ 0) :
    ∃ ψ' : HomogeneousLocalization.Away (projModelGradingCR W.toProjective)
        (Ideal.Quotient.mk (projModelHomogeneousIdealCR W.toProjective).toIdeal
          (MvPolynomial.X k : MvPolynomial (Fin 3) R)) →ₐ[R] F,
      x.1 = Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ (projModelAffineOpenCoverCR R W.toProjective).openCover.f k :=
  (WeierstrassProjModel.exists_pointEval W F hΔF).2.1 x i ψ hfac k hk

theorem kw_ev_map_mul (hΔF : algebraMap R F W.Δ ≠ 0)
    (hcov : KwLRSixUCoverage W) (hcompat : KwLRPerChartCompat W) (houter : KwLROuterCompat W)
    (x y : SchemeHomOver (kw_lrAptb_tF (R := R) F) (projModelStrCR W.toProjective))
    (h : (pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ kw_lrAddMorphism W hcov hcompat houter) ≫ projModelStrCR W.toProjective = kw_lrAptb_tF (R := R) F) :
    kw_ev_e W F hΔF ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ kw_lrAddMorphism W hcov hcompat houter, h⟩
      = kw_ev_e W F hΔF x + kw_ev_e W F hΔF y := by
  obtain ⟨i, ψᵢ, hx⟩ := kw_ev_factor W F hΔF x
  obtain ⟨j, ψⱼ, hy⟩ := kw_ev_factor W F hΔF y
  obtain ⟨k, ψₖ, hs⟩ := kw_ev_factor W F hΔF
    ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ kw_lrAddMorphism W hcov hcompat houter, h⟩
  apply WeierstrassCurve.Projective.Point.ext
  rw [WeierstrassCurve.Projective.Point.add_point, kw_ev_point W F hΔF _ k ψₖ hs,
    kw_ev_point W F hΔF x i ψᵢ hx, kw_ev_point W F hΔF y j ψⱼ hy]
  exact WeierstrassProjModel.kw_a2_map_mul_of_delta_ne_zero W F hΔF hcov hcompat houter i j ψᵢ ψⱼ k ψₖ x y
    hx hy hs

end WeierstrassProjModel
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end MEGA_EvalBridge
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

section MEGA_DensityInstances_lean

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace WeierstrassProjModel
p2m_export "WeierstrassProjModel" "ext_of_isSchemeTheoreticallyDominant_of_isSeparated projModelHomogeneousIdealCR projModelGradingCR projModelCR projModelStrCR kw_pbac_awayAlgebra KwLRSixUCoverage KwLRPerChartCompat projModelAffineOpenCoverCR KwLROuterCompat kw_lrAddMorphism kw_lrAptb_tF kw_lrApt_WF kw_lrApt_chartEval exists_pointEval addMorphism_over kw_a2_map_mul_of_delta_ne_zero"
p2m_open "WeierstrassProjModel"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

section DensityInstances

variable [IsDomain R] [IsNoetherianRing R]
  (hsm : Smooth (projModelStrCR W.toProjective))
  (hgi : GeometricallyIntegral (projModelStrCR W.toProjective))
  (hΔ : IsUnit W.Δ)
  (hcov : KwLRSixUCoverage W) (hcompat : KwLRPerChartCompat W) (houter : KwLROuterCompat W)

set_option quotPrecheck false in
local notation "E" => projModelCR W.toProjective
set_option quotPrecheck false in
local notation "π" => projModelStrCR W.toProjective
set_option quotPrecheck false in
local notation "madd" => kw_lrAddMorphism W hcov hcompat houter

include hsm hgi hΔ in

theorem kw_lrDens_comm :
    pullback.lift (pullback.snd π π) (pullback.fst π π) pullback.condition.symm ≫ madd = madd := by
  haveI : Smooth π := hsm
  haveI : GeometricallyIntegral π := hgi
  haveI : IsIntegral ↑(pullback π π) := Density.isIntegral_pullback₂ π
  letI : Algebra R (pullback π π).functionField :=
    Density.functionFieldAlgebra (pullback.fst π π ≫ π)
  have hΔF : algebraMap R (pullback π π).functionField W.Δ ≠ 0 := (hΔ.map _).ne_zero
  exact Density.swap_mul_eq_mul madd (kw_lrAddMorphism_over W hcov hcompat houter)
    (Density.genericInclusion_comp (pullback.fst π π ≫ π))
    (kw_ev_e W _ hΔF) (kw_ev_injective W _ hΔF)
    (fun x y => kw_ev_map_mul W _ hΔF hcov hcompat houter x y _)

end DensityInstances
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end WeierstrassProjModel
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

end MEGA_DensityInstances_lean
p2m_reactivate "P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel.Density"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra _root_.WeierstrassProjModel _root_.P2MW.S_WeierstrassProjModel_addMorphism_comm.WeierstrassProjModel in
theorem solution.{u} {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (W : WeierstrassCurve R)
    (hsm : Smooth (projModelStrCR W.toProjective))
    (hgi : GeometricallyIntegral (projModelStrCR W.toProjective)) (hΔ : IsUnit W.Δ)
    (hcov : KwLRSixUCoverage W) (hcompat : KwLRPerChartCompat W) (houter : KwLROuterCompat W) :
    pullback.lift (pullback.snd (projModelStrCR W.toProjective) (projModelStrCR W.toProjective))
        (pullback.fst (projModelStrCR W.toProjective) (projModelStrCR W.toProjective))
        pullback.condition.symm
      ≫ kw_lrAddMorphism W hcov hcompat houter = kw_lrAddMorphism W hcov hcompat houter :=
  WeierstrassProjModel.kw_lrDens_comm W hsm hgi hΔ hcov hcompat houter

end S_WeierstrassProjModel_addMorphism_comm
end P2MW
export P2MW.S_WeierstrassProjModel_addMorphism_comm (solution)
