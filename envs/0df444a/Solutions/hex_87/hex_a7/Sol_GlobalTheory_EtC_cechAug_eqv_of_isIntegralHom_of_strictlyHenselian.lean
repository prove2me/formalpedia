-- Prove2me | solution 1 for GlobalTheory.EtC.cechAug_eqv_of_isIntegralHom_of_strictlyHenselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:41:22.529945+00:00
-- url     : https://prove2.me/submissions/ce4b7ad1-c9a1-4756-81bd-9e4485b64c04

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalenceStatement
import Definitions.hex_cb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullbackStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSectionStatement
import Definitions.hex_07.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitaryStatement
import Definitions.hex_f6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivOfLocallyConstantBijectiveStatement
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLocallyConstantComapAlgClosureTensorOfHStatement
import Definitions.hex_22.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCyclotomicPrimitiveRootsOfStrictlyHenselStatement
import Definitions.hex_04.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistIsFreeRankOneOnGeneratorSectionStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelwiseEquivalenceIntegralPullbackStatement
import Definitions.hex_53.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalencePullbackIntegralAffineStatement
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAugEqvOfIsIntegralHomOfStrictlyHenselian
import Theorems.hex_75.hex_ae.Thm_GlobalTheory_EtC_IntDescent_L1
import Theorems.hex_e9.hex_71.Thm_GlobalTheory_T_cechNerve_levelwise_equivalence_integral_pullback
import Theorems.hex_01.hex_3c.Thm_GlobalTheory_T_etaleCechAugmentation_equiv_of_section
import Theorems.hex_86.hex_4d.Thm_GlobalTheory_T_etaleCechNerve_baseChange_isPullback
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_T_etaleCohomologyEquivalence_basic_properties
import Theorems.hex_33.hex_93.Thm_GlobalTheory_T_etaleCohomologyEquivalence_pullback_integral_affine
import Theorems.hex_2d.hex_5c.Thm_GlobalTheory_T_exists_point_algClosure_residueField_of_integral_surjective
import Theorems.hex_ce.hex_be.Thm_GlobalTheory_T_levelwiseEquivalence_isEquivalence
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open IntDescent
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A], SH A → IsUnit (q : A) →
    ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of A)), IsIntegralHom g → Surjective g → Eqv _ (cechAug g) (tw q i) := by
  intro q i A _ hSH hq Y g hg hsurj
  obtain ⟨_, _⟩ := hSH
  set Ω := AlgebraicClosure (IsLocalRing.ResidueField A)
  set u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom (algebraMap A Ω)) with hu_def
  have hpb : IsPullback (pullback.fst g u) (pullback.snd g u) g u := IsPullback.of_hasPullback g u
  obtain ⟨m, hm, -⟩ := GlobalTheory.T.etaleCechNerve_baseChange_isPullback _ _ _ _ (pullback.fst g u) (pullback.snd g u) g u hpb
  have hsq : ∀ (Z Z' : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of A)) (h' : Z' ⟶ Spec (CommRingCat.of Ω)) (φ : Z' ⟶ Z),
      IsIntegralHom h → IsPullback φ h' h u → Eqv (ZMod q) (sch.map φ) (tw q i) :=
    GlobalTheory.T.etaleCohomologyEquivalence_pullback_integral_affine (ZMod q) (tw q i) A Ω (fun B _ _ _ => L1 q i A hq B)
  have hEm : Eqv (ZMod q) m (tw q i) :=
    GlobalTheory.T.levelwiseEquivalence_isEquivalence (ZMod q) m (tw q i) (GlobalTheory.T.cechNerve_levelwise_equivalence_integral_pullback (ZMod q) (tw q i) _ _ _ _ _ _ g u hpb hg hsq m hm)
  have hEu : Eqv (ZMod q) (sch.map u) (tw q i) :=
    hsq _ _ (𝟙 _) (𝟙 _) u inferInstance (IsPullback.id_vert u)
  obtain ⟨s, hs⟩ := GlobalTheory.T.exists_point_algClosure_residueField_of_integral_surjective A Y g hg hsurj
  have hEs : Eqv (ZMod q) (cechAug (pullback.snd g u)) (tw q i) :=
    GlobalTheory.T.etaleCechAugmentation_equiv_of_section (ZMod q) (tw q i) _ _ (pullback.snd g u) (pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp]))
      (pullback.lift_snd _ _ _)
  obtain ⟨-, hcomp, -, -⟩ := GlobalTheory.T.etaleCohomologyEquivalence_basic_properties (ZMod q) (tw q i)
  have h1 : Eqv (ZMod q) (cechAug (pullback.snd g u) ≫ sch.map u) (tw q i) :=
    (hcomp _ _ _ _ _).1 hEs hEu
  rw [← hm.w] at h1
  exact (hcomp _ _ _ _ _).2.1 hEm h1
end GlobalTheory.EtC
