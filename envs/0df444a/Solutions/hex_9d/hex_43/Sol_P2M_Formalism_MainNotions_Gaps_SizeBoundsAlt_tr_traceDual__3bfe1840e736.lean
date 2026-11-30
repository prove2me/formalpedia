-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_traceDual__3bfe1840e736
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:10:25.198851+00:00
-- url     : https://prove2.me/submissions/8ff06f6b-fcbe-4943-ba58-f28aace5f1aa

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
import Theorems.hex_6c.hex_a9.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_exists_c
import Theorems.hex_16.hex_4e.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_c_unique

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
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V]
    (ℓ : V →+ ℚ) : ∃ cf : V →ₗ[K] K, ∀ (a : K) f, Algebra.trace ℚ K (a * cf f) = ℓ (a • f) := by
  have hex : ∀ f : V, ∃ c : K, ∀ a, Algebra.trace ℚ K (a * c) = ℓ (a • f) := fun f =>
    tr_exists_c K (ℓ.comp ((smulAddHom K V).flip f))
  choose c hc using hex
  refine ⟨{ toFun := c, map_add' := ?_, map_smul' := ?_ }, fun a f => hc f a⟩
  · intro f g
    apply tr_c_unique
    intro a
    rw [hc, mul_add, map_add, hc, hc, smul_add, map_add]
  · intro b f
    apply tr_c_unique
    intro a
    rw [hc, RingHom.id_apply, smul_eq_mul, ← mul_assoc, hc, smul_smul]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
