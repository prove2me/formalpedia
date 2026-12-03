-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:52.638332+00:00
-- url     : https://prove2.me/submissions/37e79a98-e13b-480b-8f16-14866a047b0c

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
import Theorems.hex_75.hex_18.Thm_GlobalTheory_EtC_PicardFirstCohomology_UCoc_map
import Theorems.hex_32.hex_73.Thm_GlobalTheory_T_etale_cocycle_coboundary_iff
import Theorems.hex_0b.hex_a4.Thm_GlobalTheory_T_pic_faithfullyFlat_descent_unitCocycles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicardFirstCohomology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable (A : Type) [CommRing A]
variable {A} {B : Type} [CommRing B] [Algebra A B]
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution {C : Type} [CommRing C] [Algebra A C] [Algebra.Etale A B] [Module.FaithfullyFlat A B]
    [Algebra.Etale A C] [Module.FaithfullyFlat A C] (φ : B →ₐ[A] C) {w : (B ⊗[A] B)ˣ} (hw : UCoc A B w) :
    ∃ (wC : (C ⊗[A] C)ˣ) (hC : UCoc A C wC), cg A C (zOf hC) = cg A B (zOf hw) ∧ cd A C wC = cd A B w := by
  have hC : UCoc A C (Units.map (Algebra.TensorProduct.map φ φ).toRingHom.toMonoidHom w) := UCoc_map φ hw rfl
  refine ⟨_, hC, ?_, ?_⟩
  · exact (Classical.choose_spec (GlobalTheory.T.etale_cocycle_coboundary_iff ℤ Gm A) B).2.2.2 C φ (zOf hw) (zOf hC)
      (by rw [zOf_coe, zOf_coe, gmOf_nat]; rfl)
  · exact (Classical.choose_spec (GlobalTheory.T.pic_faithfullyFlat_descent_unitCocycles A) B).2.2.2.2 C φ w _ hw rfl
end GlobalTheory.EtC.PicardFirstCohomology
