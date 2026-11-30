-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.exists_vAdd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:20.984652+00:00
-- url     : https://prove2.me/submissions/0695e8f4-8587-4bfd-8c45-7a45cdd1c919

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
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_additiveValuation_zpow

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
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (m : ℤ) : ∃ t : K, t ≠ 0 ∧ vAdd la t = m := by
  obtain ⟨π, hπ⟩ := la.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨π ^ m, zpow_ne_zero _ hπ0, ?_⟩
  rw [additiveValuation_zpow]
  unfold vAdd
  rw [hπ, WithZero.log_exp]
  ring
end Formalism.MainNotions.Gaps.SizeBoundsAlt
