-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.gp_mlat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:49:06.406432+00:00
-- url     : https://prove2.me/submissions/c9fa2314-67ed-42f7-b29d-f71d8b71f6f3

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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (X : PJ D B P j) (w w' : WeightFamilies.Wt D j) (F : B.Cusp j w) (F' : B.Cusp j w')
    (hF : F ∈ B.Mlat j w) (hF' : F' ∈ B.Mlat j w') :
    ∃ H : B.Cusp j (wadd w w'), X.inc _ H = X.inc w F * X.inc w' F' ∧ H ∈ B.Mlat j _ := by
  obtain ⟨H, hH⟩ := X.inc_mul w w' F F'
  refine ⟨H, hH.symm, (X.Mlat_eq _ H).mpr fun la y => ?_⟩
  rw [← hH, X.vAt_mul]
  exact add_nonneg ((X.Mlat_eq w F).mp hF la y) ((X.Mlat_eq w' F').mp hF' la y)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
