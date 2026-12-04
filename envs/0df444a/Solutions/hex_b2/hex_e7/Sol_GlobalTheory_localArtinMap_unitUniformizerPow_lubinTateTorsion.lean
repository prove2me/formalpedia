-- Prove2me | solution 1 for GlobalTheory.localArtinMap_unitUniformizerPow_lubinTateTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:40.155577+00:00
-- url     : https://prove2.me/submissions/99a1b308-4a57-48c2-9679-7d6a810bd891

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTorsionGaloisAction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ef.hex_f8.Thm_GroundTheory_LocalField_FormalGroup_lubinTateGalPointMap_val
import Theorems.hex_5f.hex_c3.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion
import Theorems.hex_76.hex_bc.Thm_GroundTheory_LocalField_exists_lubinTate_action
import Theorems.hex_fc.hex_93.Thm_GroundTheory_LocalField_isAbelianGalois_of_mul_comm
import Theorems.hex_4c.hex_d5.Thm_GroundTheory_LocalField_lubinTateField_mul_comm
import Theorems.hex_1d.hex_04.Thm_GroundTheory_LocalField_restrictAb_apply
import Theorems.hex_95.hex_ef.Thm_GroundTheory_LocalField_restrictAb_localArtinMap_lubinTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Ω : Type) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [Algebra K Ω]
    [ValuativeExtension K Ω] [IsSepClosure K Ω] {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
    (hf : IsLubinTateSeries π f) (u : 𝒪[K]ˣ) (k : ℤ) (n : ℕ) (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) :
    x ∈ lubinTateTorsion Ω (hπ := hπ) hf n →
    ∃ hz : x.val ∈ maximalAbelianExtension K Ω,
      ((localArtinMap K Ω (unitUniformizerPow hπ u k) ⟨x.val, hz⟩ : maximalAbelianExtension K Ω) : Ω) =
        (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x).val := by
  intro hx
  haveI : IsSepClosed Ω := IsSepClosure.sep_closed K

  have hx' : x ∈ lubinTateTorsion Ω (hπ := hπ) hf (n + 1) := by
    rw [mem_lubinTateTorsion] at hx ⊢
    rw [pow_succ', mul_smul, hx, smul_zero]
  have hab : IsAbelianGalois K (lubinTateField Ω hπ hf (n + 1) ⊔ ⊥ : IntermediateField K Ω) := by
    rw [sup_bot_eq]
    exact isAbelianGalois_of_mul_comm _ (lubinTateField_mul_comm hπ hf (n + 1))
  have hmem : x.val ∈ (lubinTateField Ω hπ hf (n + 1) ⊔ ⊥ : IntermediateField K Ω) :=
    le_sup_left (a := lubinTateField Ω hπ hf (n + 1)) (val_mem_lubinTateField hπ hf hx')
  refine ⟨le_maximalAbelianExtension _ hmem, ?_⟩
  obtain ⟨τ, hτd, hτ⟩ := exists_lubinTate_action (Ω := Ω) hπ hf n.succ_pos u k
  have h := restrictAb_localArtinMap_lubinTate hπ hf n.succ_pos ⊥ bot_le u k τ hτd hτ
  have e := congrArg (fun σ => (((σ ⟨x.val, hmem⟩ :
    (lubinTateField Ω hπ hf (n + 1) ⊔ ⊥ : IntermediateField K Ω))) : Ω)) h
  rw [restrictAb_apply, AlgEquiv.restrictNormalHom_apply] at e
  rw [e, ← lubinTateGalPointMap_val, hτ x hx']
end GlobalTheory
