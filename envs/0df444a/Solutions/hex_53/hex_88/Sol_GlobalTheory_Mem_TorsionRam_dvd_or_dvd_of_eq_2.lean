-- Prove2me | solution 2 for GlobalTheory.Mem.TorsionRam.dvd_or_dvd_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:28:09.610053+00:00
-- url     : https://prove2.me/submissions/90c45ff1-29b6-4d40-a896-5eaffa3b428d

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Theorems.hex_31.hex_1c.Thm_GlobalTheory_Mem_TorsionRam_dvd_or_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
namespace GlobalTheory.Mem.TorsionRam
theorem _root_.solution (d : ℕ) (F H M : IntermediateField ℚ ℂ) [NumberField F] [NumberField H] [NumberField M]
    (A : WeierstrassCurve F) (h1 : F ≤ H)
    (hM : M = H ⊔ IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12)) (hA : HasGoodReductionOutside d A)
    (p : ℕ) (hp : p.Prime) (h : p ∣ (discr M).natAbs) : p ∣ 6 * d ∨ p ∣ (discr H).natAbs := by
  have h2 : H ≤ M := le_sup_left.trans hM.ge
  have h3 : IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12) ≤ M := le_sup_right.trans hM.ge
  let : Algebra F H := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra H M := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  let : Algebra F M := (IntermediateField.inclusion (h1.trans h2)).toRingHom.toAlgebra
  have : IsScalarTower F H M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F H ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower H M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine dvd_or_dvd A (fun z hz => ⟨⟨z, h3 (IntermediateField.subset_adjoin ℚ _ hz)⟩, rfl⟩) ?_ d hA p hp h
  intro T hH hS z
  let T' : IntermediateField ℚ ℂ := (T.map (algebraMap M ℂ)).toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  have h4 : M ≤ T' := by
    refine hM.le.trans
      (sup_le (fun a ha => ⟨_, hH ⟨a, ha⟩, rfl⟩) (IntermediateField.adjoin_le_iff.2 fun a ha => ?_))
    exact ⟨⟨a, h3 (IntermediateField.subset_adjoin ℚ _ ha)⟩, hS _ ha, rfl⟩
  obtain ⟨t, ht, e⟩ := h4 z.2
  rwa [← show t = z from Subtype.ext e]
end GlobalTheory.Mem.TorsionRam
