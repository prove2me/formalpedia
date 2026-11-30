-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateLimitGalEquiv_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:01.0329+00:00
-- url     : https://prove2.me/submissions/55b0fecd-5d24-4b0c-a2eb-25ed93510f89

import Mathlib
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Theorems.hex_04.hex_32.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_lubinTateLimitGalEquiv
import Theorems.hex_0a.hex_73.Thm_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply
import Theorems.hex_43.hex_1c.Thm_GroundTheory_LocalField_FormalGroup_coe_unitsMk
import Theorems.hex_5e.hex_f3.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_eq_of_apply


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
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (u : 𝒪[K]ˣ)
    (σ : lubinTateLimit Ω hπ ≃ₐ[K] lubinTateLimit Ω hπ) :
    lubinTateLimitGalEquiv hπ hf u = σ ↔
      ∀ (n : ℕ) (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) (hx : x ∈ lubinTateTorsion Ω hf n),
        ((σ ⟨x.val, lubinTateField_le_lubinTateLimit hπ hf n (val_mem_lubinTateField hπ hf hx)⟩ :
          lubinTateLimit Ω hπ) : Ω) = ((u : 𝒪[K]) • x).val := by
  constructor
  · rintro rfl n x hx
    exact lubinTateLimitGalEquiv_apply hπ hf u hx
  · intro h
    refine lubinTateLimit_ext hπ hf fun n => Units.ext ?_
    rw [lubinTateChar_lubinTateLimitGalEquiv, coe_unitsMk,
      lubinTateChar_eq_of_apply hπ hf _ σ _ fun x hx => h n x hx]
end GroundTheory.LocalField.FormalGroup
