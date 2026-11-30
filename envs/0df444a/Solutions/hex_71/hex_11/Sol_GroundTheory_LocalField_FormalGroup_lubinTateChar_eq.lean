-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:38:51.566245+00:00
-- url     : https://prove2.me/submissions/168b3a86-d2fa-41c9-ab0b-535ae9f54df7

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply
import Theorems.hex_1b.hex_2a.Thm_GroundTheory_LocalField_FormalGroup_algEquiv_psEval_coe
import Theorems.hex_67.hex_97.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_spec
import Theorems.hex_5e.hex_f3.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_eq_of_apply
import Theorems.hex_d6.hex_5a.Thm_GroundTheory_LocalField_FormalGroup_lubinTatePointEquiv_mem_torsion_iff
import Theorems.hex_24.hex_cf.Thm_GroundTheory_LocalField_FormalGroup_lubinTatePointEquiv_val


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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g) {n : ℕ}
    {E : IntermediateField K Ω} (hEf : lubinTateField Ω hπ hf n ≤ E)
    (hEg : lubinTateField Ω hπ hg n ≤ E) (σ : E ≃ₐ[K] E) :
    lubinTateChar hπ hf n hEf σ = lubinTateChar hπ hg n hEg σ := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (lubinTateChar hπ hf n hEf σ : 𝒪[K] ⧸ Ideal.span {π ^ n})
  apply Units.ext
  rw [← ha, lubinTateChar_eq_of_apply hπ hg hEg σ a]
  intro y hy
  obtain ⟨x, rfl⟩ := (lubinTatePointEquiv hg hf).surjective y
  have hx : x ∈ lubinTateTorsion Ω hf n := (lubinTatePointEquiv_mem_torsion_iff hg hf n x).mp hy
  set τ := restrictAut hEf σ
  have hyF : (lubinTatePointEquiv hg hf x).val ∈ lubinTateField Ω hπ hf n :=
    val_mem_lubinTateField_of_mem hπ hf hg hy
  have h1 : ((σ ⟨(lubinTatePointEquiv hg hf x).val, hEg (val_mem_lubinTateField hπ hg hy)⟩ : E) : Ω)
      = ((τ ⟨(lubinTatePointEquiv hg hf x).val, hyF⟩ : lubinTateField Ω hπ hf n) : Ω) :=
    (restrictAut_apply hEf σ ⟨_, hyF⟩).symm
  rw [h1]
  have h2 := algEquiv_psEval_coe τ (lubinTateHom hπ hg hf 1).toPowerSeries
    ⟨x.val, val_mem_lubinTateField hπ hf hx⟩ x.valuation_lt_one hyF
  refine h2.trans ?_
  rw [← map_smul, lubinTatePointEquiv_val]
  congr 2
  funext _
  rw [restrictAut_apply]
  exact lubinTateChar_spec hπ hf hEf σ hx a ha
end GroundTheory.LocalField.FormalGroup
