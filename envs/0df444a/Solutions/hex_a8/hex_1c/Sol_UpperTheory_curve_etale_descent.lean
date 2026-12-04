-- Prove2me | solution 1 for UpperTheory.curve_etale_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:59.793252+00:00
-- url     : https://prove2.me/submissions/888f3e92-7bac-4c07-8ca9-801474cd094d

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechDescentTwistOfProperSurjectiveStrictlyHensel
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EquivOfStalkwiseBaseChange
import Definitions.hex_8a.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistFinitary
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_cb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullbackStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_cd.hex_9c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CurveEtaleDescent
import Theorems.hex_86.hex_4d.Thm_GlobalTheory_T_etaleCechNerve_baseChange_isPullback
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_T_etaleCohomologyEquivalence_basic_properties
import Theorems.hex_8f.hex_ad.Thm_GlobalTheory_T_exists_representable_cech_level_of_stable
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_c6.hex_10.Thm_UpperTheory_Cb_equiv_of_stalkwise_base_change
import Theorems.hex_55.hex_ed.Thm_UpperTheory_Cb_tateTwist_finitary
import Theorems.hex_ec.hex_06.Thm_UpperTheory_cech_descent_twist_of_proper_surjective_strictly_henselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
private theorem qcqs_id (X : Scheme.{0}) : QcqsOver (𝟙 (sch.obj X)) := by
  intro k
  refine ⟨X, 𝟙 X, Iso.refl _, inferInstance, inferInstance, ?_⟩
  simp
  exact Category.id_comp _
private theorem qcqs_cech {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f] :
    QcqsOver (cechAug f ≫ 𝟙 (sch.obj X)) := by
  intro k
  obtain ⟨Z, π, e, hπ, he⟩ := GlobalTheory.T.exists_representable_cech_level_of_stable @IsProper Y X f inferInstance k
  haveI := hπ
  refine ⟨Z, π ≫ f, e, inferInstance, inferInstance, ?_⟩
  simpa using he
private theorem stalk_eqv (R : Type) [CommRing R] (F : Shv R) {Y X T : Scheme.{0}} (f : Y ⟶ X) (s : T ⟶ X)
    (h : Eqv R (cechAug (pullback.snd f s)) F) :
    Eqv R ((bcMap (cechAug f) (𝟙 (sch.obj X))).app (Over.mk s)) F := by
  obtain ⟨hiso, hcomp, -, -⟩ := GlobalTheory.T.etaleCohomologyEquivalence_basic_properties R F
  obtain ⟨m, hpb, -⟩ := GlobalTheory.T.etaleCechNerve_baseChange_isPullback Y X (pullback f s) T (pullback.fst f s) (pullback.snd f s) f s
    (IsPullback.of_hasPullback f s)
  have hpb' : IsPullback m (cechAug (pullback.snd f s)) (cechAug f ≫ 𝟙 (sch.obj X)) (sch.map s) := by
    rw [Category.comp_id]
    exact hpb
  let g : pullback (cechAug f ≫ 𝟙 (sch.obj X)) (sch.map s) ⟶ pullback (𝟙 (sch.obj X)) (sch.map s) :=
    (bcMap (cechAug f) (𝟙 (sch.obj X))).app (Over.mk s)
  have hsnd : g ≫ pullback.snd (𝟙 (sch.obj X)) (sch.map s)
      = pullback.snd (cechAug f ≫ 𝟙 (sch.obj X)) (sch.map s) := by
    dsimp only [g, bcMap]
    erw [pullback.lift_snd]
    exact Category.comp_id _
  have hQ : Eqv R (pullback.snd (𝟙 (sch.obj X)) (sch.map s)) F := hiso _ _ _ inferInstance
  have hι : Eqv R hpb'.isoPullback.hom F := hiso _ _ _ inferInstance
  have key : (hpb'.isoPullback.hom ≫ g) ≫ pullback.snd (𝟙 (sch.obj X)) (sch.map s)
      = cechAug (pullback.snd f s) := by
    rw [Category.assoc, hsnd, hpb'.isoPullback_hom_snd]
  have h1 : Eqv R (hpb'.isoPullback.hom ≫ g) F := by
    refine (hcomp _ _ _ _ _).2.2 hQ ?_
    rw [key]
    exact h
  exact ((hcomp _ _ _ _ _).2.1 hι h1 : Eqv R g F)
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace UpperTheory
theorem _root_.solution :
    LateralTheory.E.E4.LeafDesc := by
  intro hH q _ k _ hq Y X p _ f _ _ i
  refine UpperTheory.Cb.equiv_of_stalkwise_base_change (ZMod q) (tw q i) X _ _ (cechAug f) (𝟙 (sch.obj X)) (UpperTheory.Cb.tateTwist_finitary q i)
    (qcqs_cech f) (qcqs_id X) ?_
  intro O _ s hs
  apply stalk_eqv
  have hqO : IsUnit ((q : ℕ) : O) := by
    have φ := Spec.preimage (s ≫ p)
    simpa using hq.map φ.hom
  exact UpperTheory.cech_descent_twist_of_proper_surjective_strictly_henselian hH q O hs.1 hqO (pullback.snd f s) i
end UpperTheory
