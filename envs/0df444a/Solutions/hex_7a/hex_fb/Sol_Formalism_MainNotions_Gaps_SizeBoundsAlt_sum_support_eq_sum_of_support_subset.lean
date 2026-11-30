-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_support_eq_sum_of_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:46:24.073093+00:00
-- url     : https://prove2.me/submissions/5f14eb35-a28f-4e1d-9829-4c3cd442b27d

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
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
variable {inc n}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {A : Type} [AddCommGroup A] {m : A → ℝ} (h0 : m 0 = 0) (c : (ι →₀ ℕ) →₀ A)
    (S : Finset (ι →₀ ℕ)) (hS : c.support ⊆ S) : ∑ β ∈ c.support, m (c β) = ∑ β ∈ S, m (c β) := by
  refine Finset.sum_subset hS fun β _ hβ => ?_
  rw [Finsupp.notMem_support_iff.mp hβ, h0]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
