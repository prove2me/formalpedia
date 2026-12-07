-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_twist_subgroup_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:19:23.619498+00:00
-- url     : https://prove2.me/submissions/a10b6086-0730-48f5-b268-05c2ac2bf6bd

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
variable {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (s : G)
include hH
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution : ∃ I : Subgroup G, ∀ x, x ∈ I ↔ ∃ h ∈ H, x = s * h * s⁻¹ * h⁻¹ := by
  have hc : ∀ a ∈ H, s * a * s⁻¹ ∈ H := fun a ha => Subgroup.Normal.conj_mem inferInstance a ha s
  refine ⟨{ carrier := {x | ∃ h ∈ H, x = s * h * s⁻¹ * h⁻¹}
            one_mem' := ⟨1, H.one_mem, by group⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, H.mul_mem ha hb, ?_⟩
    have h1 := hH a⁻¹ (H.inv_mem ha) (s * b * s⁻¹ * b⁻¹) (H.mul_mem (hc b hb) (H.inv_mem hb))
    calc s * a * s⁻¹ * a⁻¹ * (s * b * s⁻¹ * b⁻¹) = s * a * s⁻¹ * (a⁻¹ * (s * b * s⁻¹ * b⁻¹)) := by group
      _ = s * a * s⁻¹ * ((s * b * s⁻¹ * b⁻¹) * a⁻¹) := by rw [h1]
      _ = _ := by group
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, H.inv_mem ha, ?_⟩
    have h1 := hH a ha (s * a⁻¹ * s⁻¹) (hc _ (H.inv_mem ha))
    calc (s * a * s⁻¹ * a⁻¹)⁻¹ = a * (s * a⁻¹ * s⁻¹) := by group
      _ = _ := by rw [h1]; group
end ReciprocityTheory.DiscreteGroups.LocalClassField
