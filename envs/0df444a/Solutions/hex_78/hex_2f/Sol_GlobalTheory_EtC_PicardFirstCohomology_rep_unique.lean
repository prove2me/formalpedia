-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.rep_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:27:49.812189+00:00
-- url     : https://prove2.me/submissions/f01f9a57-9019-4215-a42b-b4ba8cfba757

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
import Theorems.hex_30.hex_5a.Thm_GlobalTheory_EtC_PicardFirstCohomology_zOf_mul
import Theorems.hex_6d.hex_ec.Thm_GlobalTheory_EtC_PicardFirstCohomology_zOf_inv
import Theorems.hex_64.hex_bd.Thm_GlobalTheory_EtC_PicardFirstCohomology_cd_mul
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_EtC_PicardFirstCohomology_cg_zero_iff
import Theorems.hex_55.hex_9f.Thm_GlobalTheory_EtC_PicardFirstCohomology_common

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
variable {A : Type} [CommRing A]
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution {x : H ℤ (sp A) Gm 1} {c c' : CommRing.Pic A} (h : Rep x c) (h' : Rep x c') : c = c' := by
  obtain ⟨C, _, _, _, _, w, hw, v, hv, e1, rfl, e2, rfl⟩ := common h h'
  have hq := UCoc_mul hw (UCoc_inv hv)
  have h0 : cg A C (zOf hq) = 0 := by rw [zOf_mul hw (UCoc_inv hv), zOf_inv hv, map_add, map_neg, e1, e2, add_neg_cancel]
  rw [cg_zero_iff] at h0
  have : w = (w * v⁻¹) * v := by rw [inv_mul_cancel_right]
  rw [this, cd_mul hq hv, h0, one_mul]
end GlobalTheory.EtC.PicardFirstCohomology
