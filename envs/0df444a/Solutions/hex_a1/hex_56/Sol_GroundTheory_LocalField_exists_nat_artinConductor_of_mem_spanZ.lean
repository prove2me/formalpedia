-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_artinConductor_of_mem_spanZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:43:16.549868+00:00
-- url     : https://prove2.me/submissions/c0c3b3a4-faab-4b94-85c7-f557c930a5bf

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_bf.hex_8b.Thm_GroundTheory_LocalField_exists_int_charArtinConductor_of_mem_spanZ
import Theorems.hex_f2.hex_eb.Thm_GroundTheory_LocalField_artinConductor_eq_charArtinConductor
import Theorems.hex_51.hex_27.Thm_GroundTheory_LocalField_artinConductor_nonneg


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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}
namespace GroundTheory.LocalField
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) (h : ρ.character ∈ spanZ E) :
    ∃ n : ℕ, artinConductor ρ = n := by
  obtain ⟨k, hk⟩ := exists_int_charArtinConductor_of_mem_spanZ h
  have hq : artinConductor ρ = k := by
    apply Rat.cast_injective (α := ℂ)
    rw [artinConductor_eq_charArtinConductor, hk]
    push_cast
    rfl
  have hk0 : 0 ≤ k := by
    have := artinConductor_nonneg ρ
    rw [hq] at this
    exact_mod_cast this
  refine ⟨k.toNat, ?_⟩
  rw [hq]
  exact_mod_cast (Int.toNat_of_nonneg hk0).symm
end GroundTheory.LocalField
