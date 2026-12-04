-- Prove2me | solution 1 for GlobalTheory.EtC.KerLaurent.fixed_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:20:18.511002+00:00
-- url     : https://prove2.me/submissions/5d9e33de-c1dd-4316-bafb-ed9732d91a50

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
import Theorems.hex_a6.hex_9a.Thm_GlobalTheory_EtC_CupSpec_freeGen_map
import Theorems.hex_5e.hex_2f.Thm_GlobalTheory_EtC_CupSpec_freeGen_res
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_EtC_CupSpec_free_ext
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_e6.hex_d7.Thm_GlobalTheory_EtC_FreeMonoEpi_map_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KerLaurent
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
namespace GlobalTheory.EtC.KerLaurent
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {P : PSh} {X : Scheme.{0}} (e : yoneda.obj X ≅ P) (u : P ⟶ P)
    (g : X ⟶ X) (he : e.hom ≫ u = yoneda.map g ≫ e.hom) (hs : ∀ s : Sec F X, Sec.res g s = s)
    (σ : (free R).obj P ⟶ F) : (free R).map u ≫ σ = σ := by
  have key : (free R).map (yoneda.map g) ≫ ((free R).map e.hom ≫ σ) = (free R).map e.hom ≫ σ := by
    apply CupSpec.free_ext
    intro U x
    have h1 : ∀ y : U ⟶ X, freeGen R (yoneda.obj X) U y = Sec.res y (freeGen R (yoneda.obj X) X (𝟙 X)) := by
      intro y
      rw [CupSpec.freeGen_res]
      congr 1
    change Sec.map ((free R).map e.hom ≫ σ) (Sec.map ((free R).map (yoneda.map g)) (freeGen R _ U x)) = _
    rw [CupSpec.freeGen_map]
    change Sec.map ((free R).map e.hom ≫ σ) (freeGen R _ U (x ≫ g)) = _
    rw [h1, h1 x, ← CupSpec.map_res, ← CupSpec.map_res]
    have h2 : ∀ s : Sec F X, Sec.res (x ≫ g) s = Sec.res x (Sec.res g s) := by
      intro s; simp only [Sec.res, op_comp, Functor.map_comp]; rfl
    rw [h2, hs]
  have : (free R).map e.hom ≫ ((free R).map u ≫ σ) = (free R).map e.hom ≫ σ := by
    rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc, key]
  exact (cancel_epi _).1 this
end GlobalTheory.EtC.KerLaurent
