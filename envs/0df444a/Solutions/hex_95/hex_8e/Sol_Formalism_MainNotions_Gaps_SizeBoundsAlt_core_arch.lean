-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.core_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:52.190018+00:00
-- url     : https://prove2.me/submissions/471185be-7a02-4445-81c1-5ab2a1a0bb93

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
import Theorems.hex_e9.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Herm_had
import Theorems.hex_ce.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_detPoly_expand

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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (σ : K →+* ℂ) {ρ : ℕ}
    (φ : Fin ρ → V →ₗ[K] K) (C : Fin ρ → ℝ) (h : ∀ i, Hm.OpLe σ (φ i) (C i))
    (z : Fin ρ → (ι →₀ ℕ) →₀ V) (β : ι →₀ ℕ) :
    ‖σ ((detPoly φ z).coeff β)‖ ≤ (∏ i, C i) * ∏ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) := by
  classical
  have hC : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => by
    obtain ⟨a, ha, _⟩ := h i
    exact (norm_nonneg a).trans ha
  have hN : ∀ f, 0 ≤ N2 σ f := fun f => by rw [← Hm.norm_e]; exact norm_nonneg _
  rw [detPoly_expand, MvPolynomial.coeff_sum, map_sum, Finset.prod_univ_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact Hm.had σ φ C h fun k => z k (b k)
  · rw [map_zero, norm_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun k _ => hN _)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
