-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.cg_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:45.923616+00:00
-- url     : https://prove2.me/submissions/8ee2db18-7e11-43ea-90d6-680749c43e06

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCocycleCoboundaryIffStatement
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnitsStatement
import Definitions.hex_ae.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocyclesStatement
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatPicMapAlgebraEqOneStatement
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
import Theorems.hex_ea.hex_e8.Thm_GlobalTheory_EtC_PicardFirstCohomology_zOf_coe
import Theorems.hex_4c.hex_7f.Thm_GlobalTheory_EtC_PicardFirstCohomology_cobd_iff
import Theorems.hex_32.hex_73.Thm_GlobalTheory_T_etale_cocycle_coboundary_iff
import Theorems.hex_0b.hex_a4.Thm_GlobalTheory_T_pic_faithfullyFlat_descent_unitCocycles
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicardFirstCohomology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable (A : Type) [CommRing A]
variable {A} {B : Type} [CommRing B] [Algebra A B]
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution [Algebra.Etale A B] [Module.FaithfullyFlat A B] {w : (B ⊗[A] B)ˣ} (hw : UCoc A B w) :
    cg A B (zOf hw) = 0 ↔ cd A B w = 1 := by
  unfold cg cd
  rw [(Classical.choose_spec (GlobalTheory.T.etale_cocycle_coboundary_iff ℤ Gm A) B).1, (Classical.choose_spec (GlobalTheory.T.pic_faithfullyFlat_descent_unitCocycles A) B).2.1 w hw]
  calc _ ↔ ∃ b : Additive Bˣ, Additive.ofMul w =
        MonoidHom.toAdditive (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom.toMonoidHom) b -
        MonoidHom.toAdditive (Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom.toMonoidHom) b := by
        constructor
        · rintro ⟨v, hv⟩
          obtain ⟨b, rfl⟩ := (gmOf_bijective _).2 v
          refine ⟨b, ?_⟩
          rw [zOf_coe, gmOf_nat, gmOf_nat, ← map_sub] at hv
          exact (gmOf_bijective _).1 hv
        · rintro ⟨b, hb⟩
          refine ⟨gmOf _ b, ?_⟩
          rw [zOf_coe, gmOf_nat, gmOf_nat, ← map_sub]
          exact congrArg _ hb
    _ ↔ _ := cobd_iff _ _ w
    _ ↔ _ := by simp [Units.ext_iff]
end GlobalTheory.EtC.PicardFirstCohomology
