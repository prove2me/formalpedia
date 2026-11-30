-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.br_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:58.358388+00:00
-- url     : https://prove2.me/submissions/429bc4de-71c7-494f-b5b8-0a2e037b121c

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_1e.hex_d1.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_val_le_one_iff
import Theorems.hex_5a.hex_52.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_detPoly_smul
import Theorems.hex_7d.hex_36.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gc_coeff_int
import Theorems.hex_25.hex_ed.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_br_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {M : Submodule (𝓞 K) V} (hfgM : M.FG) {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V}
    (hz : ∀ k β, z k β ∈ M) (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0) (la : HeightOneSpectrum (𝓞 K)) :
    ∃ (φ : Fin ρ → V →ₗ[K] K) (β : ι →₀ ℕ), (∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) ∧
      (detPoly φ z).coeff β ≠ 0 ∧ vAdd la ((detPoly φ z).coeff β) = (gaussC M z la : ℤ) := by
  obtain ⟨φ, hφ⟩ := hW
  obtain ⟨t, ht0, ht⟩ := br_scale hfgM la φ
  have hne : detPoly (fun i => t • φ i) z ≠ 0 := by
    rw [detPoly_smul]
    exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective ι K)).mpr (pow_ne_zero _ ht0)) hφ
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h0 : 0 ≤ vAdd la ((detPoly (fun i => t • φ i) z).coeff β) :=
    (val_le_one_iff la hβ).mp (gc_coeff_int hz la _ ht β)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hmem : ({n : ℕ | ∃ (φ : Fin ρ → V →ₗ[K] K) (β : ι →₀ ℕ), (∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) ∧
      (detPoly φ z).coeff β ≠ 0 ∧ vAdd la ((detPoly φ z).coeff β) = (n : ℤ)}).Nonempty :=
    ⟨n, _, β, ht, hβ, hn⟩
  exact Nat.sInf_mem hmem
end Formalism.MainNotions.Gaps.SizeBoundsAlt
