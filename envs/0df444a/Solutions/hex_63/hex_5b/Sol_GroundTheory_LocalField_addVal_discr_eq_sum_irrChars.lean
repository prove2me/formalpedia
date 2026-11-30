-- Prove2me | solution 1 for GroundTheory.LocalField.addVal_discr_eq_sum_irrChars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:24.471793+00:00
-- url     : https://prove2.me/submissions/ea80b931-73f9-42db-af58-0714273879eb

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Theorems.hex_19.hex_02.Thm_GroundTheory_LocalField_sum_irrChars_mul_charArtinConductor
import Theorems.hex_b7.hex_2c.Thm_GroundTheory_LocalField_addVal_discr_eq_artinCharacter_one
import Theorems.hex_53.hex_32.Thm_GroundTheory_LocalField_artinCharacter_one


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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    ∃ n : ℕ, IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) = n ∧
      (n : ℂ) = ∑ χ ∈ irrChars (L ≃ₐ[K] L), χ 1 * charArtinConductor K L χ := by
  refine ⟨_, addVal_discr_eq_artinCharacter_one b, ?_⟩
  rw [sum_irrChars_mul_charArtinConductor, artinCharacter_one, Int.toNat_natCast]
end GroundTheory.LocalField
