-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.rep_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:25:49.106571+00:00
-- url     : https://prove2.me/submissions/39ad4339-7db5-4718-bc0b-f1a01582a35c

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
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_EtC_PicardFirstCohomology_cg_zero_iff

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
theorem _root_.solution {x : H ℤ (sp A) Gm 1} (h : Rep x 1) : x = 0 := by
  obtain ⟨B, _, _, _, _, w, hw, rfl, hc⟩ := h
  exact (cg_zero_iff hw).2 hc
end GlobalTheory.EtC.PicardFirstCohomology
