-- Prove2me | solution 1 for GroundTheory.LocalField.span_discr_eq_prod_irrChars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:51:32.848232+00:00
-- url     : https://prove2.me/submissions/f5604b07-bd10-45dd-9b53-1c485a541634

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_1f.hex_11.Thm_GroundTheory_LocalField_addVal_discr_eq_sum_irrChars_nat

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
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    ∃ f d : ((L ≃ₐ[K] L) → ℂ) → ℕ, (∀ χ ∈ irrChars (L ≃ₐ[K] L),
      charArtinConductor K L χ = f χ ∧ χ 1 = d χ) ∧
      Ideal.span {Algebra.discr 𝒪[K] b} =
        ∏ χ ∈ irrChars (L ≃ₐ[K] L), (IsLocalRing.maximalIdeal 𝒪[K] ^ f χ) ^ d χ := by
  obtain ⟨f, d, hfd, hval⟩ := addVal_discr_eq_sum_irrChars_nat b
  refine ⟨f, d, hfd, ?_⟩
  have hne : Algebra.discr 𝒪[K] b ≠ 0 := by
    intro h0
    rw [h0, IsDiscreteValuationRing.addVal_zero] at hval
    exact ENat.top_ne_natCast _ hval
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
  have hm : m = ∑ χ ∈ irrChars (L ≃ₐ[K] L), d χ * f χ := by
    have := IsDiscreteValuationRing.addVal_def _ u hϖ m hu
    rw [hval] at this
    exact_mod_cast this.symm
  rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, hm]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _
end GroundTheory.LocalField
