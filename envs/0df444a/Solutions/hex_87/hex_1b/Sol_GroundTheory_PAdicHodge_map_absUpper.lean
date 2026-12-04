-- Prove2me | solution 1 for GroundTheory.PAdicHodge.map_absUpper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:59.296165+00:00
-- url     : https://prove2.me/submissions/37149295-9c21-4abf-93c7-08ca249e4114

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_93.hex_14.Thm_GroundTheory_PAdicHodge_restrictAut_restrictNormalHom
import Theorems.hex_18.hex_ee.Thm_GroundTheory_PAdicHodge_restrictNormalHom_mem_of_le
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {K Ω}
variable [IsGalois K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (M : FiniteGaloisIntermediateField K Ω) (u : ℝ) :
    (absUpper K Ω u).map (AlgEquiv.restrictNormalHom (M : IntermediateField K Ω)) =
      upperRamificationGroup K (M : IntermediateField K Ω) u := by
  apply le_antisymm
  · rintro _ ⟨σ, hσ, rfl⟩
    exact hσ M
  intro τ hτ

  let t : FiniteGaloisIntermediateField K Ω → Set Gal(Ω/K) := fun M' ↦
    {σ | AlgEquiv.restrictNormalHom (M : IntermediateField K Ω) σ = τ ∧
      AlgEquiv.restrictNormalHom (M' : IntermediateField K Ω) σ ∈
        upperRamificationGroup K (M' : IntermediateField K Ω) u}
  have hmono : ∀ {M₁ M₂ : FiniteGaloisIntermediateField K Ω}, M₁ ≤ M₂ → t M₂ ⊆ t M₁ :=
    fun h σ hσ ↦ ⟨hσ.1, restrictNormalHom_mem_of_le h hσ.2⟩
  have hdir : Directed (· ⊇ ·) t := fun M₁ M₂ ↦
    ⟨M₁ ⊔ M₂, hmono le_sup_left, hmono le_sup_right⟩
  have hne : ∀ M', (t M').Nonempty := by
    intro M'
    let M'' := M ⊔ M'
    have hMM : (M : IntermediateField K Ω) ≤ M'' := (le_sup_left : M ≤ M'')
    rw [← map_upperRamificationGroup_restrictAut hMM u] at hτ
    obtain ⟨ρ, hρ, rfl⟩ := hτ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := (M'' : IntermediateField K Ω)) Ω ρ
    refine ⟨σ, (restrictAut_restrictNormalHom hMM σ).symm, ?_⟩
    exact restrictNormalHom_mem_of_le (le_sup_right : M' ≤ M'') hρ
  have hcl : ∀ M', IsClosed (t M') := by
    intro M'
    have h1 : IsClosed {σ : Gal(Ω/K) | AlgEquiv.restrictNormalHom (M : IntermediateField K Ω) σ = τ} :=
      isClosed_eq (InfiniteGalois.restrictNormalHom_continuous _) continuous_const
    have h2 : IsClosed {σ : Gal(Ω/K) | AlgEquiv.restrictNormalHom (M' : IntermediateField K Ω) σ ∈
        upperRamificationGroup K (M' : IntermediateField K Ω) u} :=
      (Set.toFinite _).isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous _)
    exact h1.inter h2
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun M' ↦ (hcl M').isCompact) hcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, fun M' ↦ (hσ M').2, (hσ M).1⟩
end GroundTheory.PAdicHodge
