-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.cobd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:43:29.910238+00:00
-- url     : https://prove2.me/submissions/4da77db9-bcc8-42bb-99d3-1dfbd124d311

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
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution {G K : Type} [CommGroup G] [CommGroup K] (r l : K →* G) (w : G) :
    (∃ b : Additive K, Additive.ofMul w = MonoidHom.toAdditive r b - MonoidHom.toAdditive l b) ↔
      ∃ b : K, w * r b = l b := by
  constructor
  · rintro ⟨b, hb⟩
    have e : w = r (Additive.toMul b) / l (Additive.toMul b) := congrArg Additive.toMul hb
    refine ⟨(Additive.toMul b)⁻¹, ?_⟩
    rw [e, map_inv, map_inv, div_mul_eq_mul_div, mul_inv_cancel, one_div]
  · rintro ⟨b, hb⟩
    refine ⟨Additive.ofMul b⁻¹, Additive.toMul.injective ?_⟩
    change w = r b⁻¹ / l b⁻¹
    rw [map_inv, map_inv, inv_div_inv, ← hb]
    exact (mul_div_cancel_right _ _).symm
end GlobalTheory.EtC.PicardFirstCohomology
