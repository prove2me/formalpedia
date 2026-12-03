-- Prove2me | solution 1 for GlobalTheory.EtC.b6pic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:30.746153+00:00
-- url     : https://prove2.me/submissions/852be8b8-7b3e-4542-9db3-9ea91fa721f0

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
import Theorems.hex_78.hex_2f.Thm_GlobalTheory_EtC_PicardFirstCohomology_rep_unique
import Theorems.hex_6f.hex_ab.Thm_GlobalTheory_EtC_PicardFirstCohomology_rep_add
import Theorems.hex_c9.hex_3d.Thm_GlobalTheory_EtC_PicardFirstCohomology_rep_exists
import Theorems.hex_fe.hex_92.Thm_GlobalTheory_EtC_PicardFirstCohomology_rep_surj
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_EtC_PicardFirstCohomology_rep_one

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
open GlobalTheory GlobalTheory.EtC
open PicardFirstCohomology
namespace GlobalTheory.EtC
theorem _root_.solution : DivisorPicardCompatibility := by
  intro A _
  choose e he using rep_exists (A := A)
  let f : H ℤ (sp A) Gm 1 →+ Additive (CommRing.Pic A) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (e x)) (fun x y => by
      rw [← ofMul_mul]
      exact congrArg Additive.ofMul (rep_unique (he (x + y)) (rep_add (he x) (he y))))
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx => rep_one ?_, fun c => ?_⟩⟩
  · have : e x = 1 := congrArg Additive.toMul hx
    exact this ▸ he x
  · obtain ⟨x, hx⟩ := rep_surj (Additive.toMul c)
    exact ⟨x, congrArg Additive.ofMul (rep_unique (he x) hx)⟩
end GlobalTheory.EtC
