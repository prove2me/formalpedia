-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_charArtinConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:53.082671+00:00
-- url     : https://prove2.me/submissions/daa3bd87-b6e0-4707-b894-ce415272a73c

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_a5.hex_c8.Thm_GroundTheory_LocalField_exists_nat_artinConductor
import Theorems.hex_f2.hex_eb.Thm_GroundTheory_LocalField_artinConductor_eq_charArtinConductor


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
namespace GroundTheory.LocalField
theorem _root_.solution {χ : (L ≃ₐ[K] L) → ℂ} (hχ : IsCharacter χ) :
    ∃ n : ℕ, charArtinConductor K L χ = n := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hχ
  obtain ⟨n, hn⟩ := exists_nat_artinConductor ρ
  exact ⟨n, by rw [← artinConductor_eq_charArtinConductor, hn]; push_cast; rfl⟩
end GroundTheory.LocalField
