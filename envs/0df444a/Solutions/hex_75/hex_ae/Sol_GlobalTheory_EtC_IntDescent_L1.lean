-- Prove2me | solution 1 for GlobalTheory.EtC.IntDescent.L1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:27.63385+00:00
-- url     : https://prove2.me/submissions/45f7ab39-86e9-4b81-b3ad-3f066f8029e5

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
import Theorems.hex_6e.hex_c1.Thm_GlobalTheory_EtC_IntDescent_isIntegral_algClosure_residue
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_EtC_IntDescent_isIntegral_tensor
import Theorems.hex_3f.hex_e9.Thm_GlobalTheory_T_bijective_locallyConstant_comap_algClosure_tensor_of_henselian
import Theorems.hex_c6.hex_44.Thm_GlobalTheory_T_etaleCohomologyEquiv_of_locallyConstant_bijective
import Theorems.hex_a8.hex_88.Thm_GlobalTheory_T_integral_strictHenselian_acyclic_finitary
import Theorems.hex_17.hex_1d.Thm_GlobalTheory_T_nonempty_cyclotomicPrimitiveRoots_of_strictlyHenselian
import Theorems.hex_9a.hex_db.Thm_GlobalTheory_T_tateTwist_finitary
import Theorems.hex_14.hex_e7.Thm_GlobalTheory_T_tateTwist_isFreeRankOne_on_generatorSection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.IntDescent
namespace GlobalTheory.EtC.IntDescent
theorem _root_.solution : ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)],
    IsUnit (q : A) → ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
    Eqv (ZMod q) (spMap (Algebra.TensorProduct.includeRight : B →ₐ[A] AlgebraicClosure (IsLocalRing.ResidueField A) ⊗[A] B).toRingHom) (tw q i) := by
  intro q i A _ _ _ hq B _ _ _
  have hSH : SH A := ⟨inferInstance, inferInstance⟩
  obtain ⟨ζ0⟩ := GlobalTheory.T.nonempty_cyclotomicPrimitiveRoots_of_strictlyHenselian q A hSH hq
  let ζ : Prim q Γ(Spec (CommRingCat.of A), ⊤) := ζ0.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have hgen := GlobalTheory.T.tateTwist_isFreeRankOne_on_generatorSection q i (Spec (CommRingCat.of A)) ζ
  haveI := isIntegral_algClosure_residue A
  haveI := isIntegral_tensor A (AlgebraicClosure (IsLocalRing.ResidueField A)) B
  have hfin := GlobalTheory.T.tateTwist_finitary q i
  have hU := GlobalTheory.T.integral_strictHenselian_acyclic_finitary (ZMod q) (tw q i) hfin A B hSH
  have hU' := GlobalTheory.T.integral_strictHenselian_acyclic_finitary (ZMod q) (tw q i) hfin A (AlgebraicClosure (IsLocalRing.ResidueField A) ⊗[A] B) hSH
  have hbij := GlobalTheory.T.bijective_locallyConstant_comap_algClosure_tensor_of_henselian (ZMod q) A B
  exact GlobalTheory.T.etaleCohomologyEquiv_of_locallyConstant_bijective (ZMod q) (tw q i) _ _ hgen (Spec (CommRingCat.of B)) _
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) _ hU hU' hbij
end GlobalTheory.EtC.IntDescent
