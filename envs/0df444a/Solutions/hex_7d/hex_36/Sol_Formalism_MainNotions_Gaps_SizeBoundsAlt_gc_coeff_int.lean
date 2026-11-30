-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.gc_coeff_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:02.928444+00:00
-- url     : https://prove2.me/submissions/8f719a4b-8756-43e8-969a-e27d91f1b51b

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
import Theorems.hex_ce.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_detPoly_expand
import Theorems.hex_20.hex_81.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gc_det_mem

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
theorem _root_.solution {M : Submodule (𝓞 K) V} {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V} (hz : ∀ k β, z k β ∈ M)
    (la : HeightOneSpectrum (𝓞 K)) (φ : Fin ρ → V →ₗ[K] K)
    (hφ : ∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) (β : ι →₀ ℕ) :
    la.valuation K ((detPoly φ z).coeff β) ≤ 1 := by
  classical
  rw [← Valuation.mem_integer_iff, detPoly_expand, MvPolynomial.coeff_sum]
  refine Subring.sum_mem _ fun b _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact gc_det_mem _ _ fun i k => (Valuation.mem_integer_iff _ _).mpr (hφ i _ (hz k _))
  · exact Subring.zero_mem _
end Formalism.MainNotions.Gaps.SizeBoundsAlt
