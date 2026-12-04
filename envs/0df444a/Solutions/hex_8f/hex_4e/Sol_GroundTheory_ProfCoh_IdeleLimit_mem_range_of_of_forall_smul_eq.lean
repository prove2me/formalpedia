-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.mem_range_of_of_forall_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:33:01.475628+00:00
-- url     : https://prove2.me/submissions/dde421a0-f968-4c0a-9664-bc82d3cdb73b

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Theorems.hex_5f.hex_00.Thm_GroundTheory_ProfCoh_IdeleLimit_smul_of_eq_of_ideleEquiv
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_3f.hex_3d.Thm_GroundTheory_ProfCoh_IdeleLimit_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield
namespace GroundTheory.ProfCoh.IdeleLimit
theorem _root_.solution (F : FiniteSubfield) (z : IdeleLimit)
    (hz : ∀ σ ∈ F.1.fixingSubgroup, σ • z = z) : z ∈ (of F).range := by
  obtain ⟨E, x, rfl⟩ := exists_of z
  let S : FiniteSubfield := ⟨F.1 ⊔ E.1, inferInstance⟩
  let M := galoisClosure S
  have hFM : F ≤ M := le_trans (show F.1 ≤ F.1 ⊔ E.1 from le_sup_left) (le_galoisClosure S)
  have hEM : E ≤ M := le_trans (show E.1 ≤ F.1 ⊔ E.1 from le_sup_right) (le_galoisClosure S)
  rw [← of_ideleMap hEM x] at hz ⊢
  let := algebraOfLE hFM
  have : IsScalarTower ℚ F.1 M.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsGalois F.1 M.1 := IsGalois.tower_top_of_isGalois ℚ F.1 M.1
  have hfix : ∀ σ : M.1 ≃ₐ[F.1] M.1, σ • ideleMap hEM x = ideleMap hEM x := by
    intro σ
    let σ' : ℚ̄ ≃ₐ[ℚ] ℚ̄ := (σ.restrictScalars ℚ).liftNormal ℚ̄
    have hσ' : ∀ y : M.1, σ' y = σ y := fun y ↦ (σ.restrictScalars ℚ).liftNormal_commutes ℚ̄ y
    have hmem : σ' ∈ F.1.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have h1 := hσ' (algebraMap F.1 M.1 ⟨y, hy⟩)
      rw [σ.commutes] at h1
      exact h1
    have h1 := hz σ' hmem
    rw [smul_of_eq_of_ideleEquiv σ' (σ : M.1 ≃+* M.1) hσ'] at h1
    rw [smul_idele_eq_ideleEquiv]
    exact of_injective M h1
  obtain ⟨d, hd⟩ := (forall_smul_eq_iff_mem_range_ideleEmbedding (K := F.1) (ideleMap hEM x)).1 hfix
  exact ⟨d, by rw [← of_ideleMap hFM d]; exact congrArg (of M) hd⟩
end GroundTheory.ProfCoh.IdeleLimit
