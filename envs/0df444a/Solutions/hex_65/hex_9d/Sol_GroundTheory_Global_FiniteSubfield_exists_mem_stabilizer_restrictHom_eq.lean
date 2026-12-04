-- Prove2me | solution 1 for GroundTheory.Global.FiniteSubfield.exists_mem_stabilizer_restrictHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:37.876523+00:00
-- url     : https://prove2.me/submissions/b97760a6-6e06-47ab-8802-1a0e23efc300

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Theorems.hex_eb.hex_fe.Thm_GroundTheory_Global_FiniteSubfield_comap_smul
import Theorems.hex_2e.hex_d7.Thm_GroundTheory_Global_Cyclotomic_exists_mem_stabilizer_of_comap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}
namespace GroundTheory.Global.FiniteSubfield
theorem _root_.solution {F E : FiniteSubfield} [Fact (F ≤ E)]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal] (τ : F.1.fixingSubgroup)
    (hτ : restrictHom (E := E) τ ∈ MulAction.stabilizer (E.1 ≃ₐ[F.1] E.1) (placeBelow P hP E).asIdeal) :
    ∃ σ : F.1.fixingSubgroup, (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) ∈ MulAction.stabilizer (ℚ̄ ≃ₐ[ℚ] ℚ̄) P ∧
      restrictHom (E := E) σ = restrictHom (E := E) τ := by
  have h : (((τ⁻¹ : F.1.fixingSubgroup) : ℚ̄ ≃ₐ[ℚ] ℚ̄) • P).comap (algebraMap (𝓞 E.1) (𝓞 ℚ̄)) =
      P.comap (algebraMap (𝓞 E.1) (𝓞 ℚ̄)) := by
    rw [comap_smul, map_inv]
    exact MulAction.mem_stabilizer_iff.1 (inv_mem hτ)
  obtain ⟨σ, hσP, hστ⟩ := Cyclotomic.exists_mem_stabilizer_of_comap_eq E.1 P τ h
  have hσF : σ ∈ F.1.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [hστ x ((Fact.out : F ≤ E) hx)]
    exact (IntermediateField.mem_fixingSubgroup_iff F.1 _).1 τ.2 x hx
  refine ⟨⟨σ, hσF⟩, hσP, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  rw [coe_restrictHom_apply, coe_restrictHom_apply]
  exact hστ x x.2
end GroundTheory.Global.FiniteSubfield
