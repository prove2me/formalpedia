-- Prove2me | solution 1 for GroundTheory.LocalField.localReciprocity_symm_lubinTateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:49.624615+00:00
-- url     : https://prove2.me/submissions/e4944c4f-59b2-45d6-bc4e-1cea7032bcd6

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_10.hex_a8.Thm_GroundTheory_LocalField_localReciprocity_symm_mk_baseUnitsEquiv
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_LocalField_reciprocity_lubinTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hf
namespace GroundTheory.LocalField
theorem _root_.solution {n : ℕ} (hn : 0 < n) (u : 𝒪[K]ˣ) (k : ℤ)
    {τ : Ω ≃ₐ[K] Ω} (hτd : unramifiedDegree K Ω τ = Multiplicative.ofAdd (k : ℤ̂))
    (hτ : ∀ x ∈ lubinTateTorsion Ω (hπ := hπ) hf n,
      lubinTateGalPointMap (hπ := hπ) hf τ x = ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x) :
    haveI : IsSepClosed Ω := IsSepClosure.sep_closed K
    (localReciprocity (lubinTateField Ω hπ hf n)).symm
        (unitUniformizerPow hπ u k : Kˣ ⧸ (normUnits K (lubinTateField Ω hπ hf n)).range) =
      Abelianization.of (τ.restrictNormal (lubinTateField Ω hπ hf n)) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  set L := lubinTateField Ω hπ hf n
  have hr := reciprocity_lubinTate hπ hf hn (fixingOpenSubgroup L)
    (by rw [coe_fixingOpenSubgroup]) (by rw [coe_fixingOpenSubgroup]; exact inf_le_left) u k τ hτd hτ
  obtain ⟨a, ha⟩ := (baseUnitsEquiv (K := K) (Ω := Ω)).surjective (unitUniformizerPow hπ u k)
  rw [← ha, MulEquiv.symm_apply_apply] at hr
  rw [← ha, localReciprocity_symm_mk_baseUnitsEquiv]
  have e : ((localClassFieldData K Ω).reciprocityAbEquiv (le_top : fixingOpenSubgroup L ≤ ⊤)
      (classFieldAxiom_units K Ω)).symm (a : tateZero Ωˣ _ _) =
      Abelianization.of (QuotientGroup.mk ⟨τ, Subgroup.mem_top τ⟩) := by
    rw [MulEquiv.symm_apply_eq, ClassFieldData.reciprocityAbEquiv_of]
    exact hr.symm
  rw [e]
  rfl
end GroundTheory.LocalField
