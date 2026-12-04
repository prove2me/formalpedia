-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slopeMaxC_of_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:32.523595+00:00
-- url     : https://prove2.me/submissions/15403c71-5c9b-491f-9927-8716ee6cb60d

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_5b.hex_d0.Thm_Formalism_MainNotions_flipTwoThree_shortDual_holds
import Theorems.hex_1b.hex_d2.Thm_Formalism_MainNotions_flipTwoThree_columnHypotheses
import Theorems.hex_74.hex_78.Thm_Formalism_MainNotions_flipTwoThree_detShift_eq_lamCol_last
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_0e.hex_de.Thm_Formalism_MainNotions_flipTwoThree_sum_natWeight_eq_colAbsShifted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (h : SlopeMaxAbs) (D : D7) : SlopeMaxC D := by
  intro u hu
  have hv : |(discr D.host.E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ D.host.E : ℝ)) = 2 * D.host.v := by
    unfold Host.v Host.rdE
    ring
  have h1 := h _ _ _ _ _ _ _ _ _ _ _ _ (columnHypotheses D u) hu.toG (fun c => by
    obtain ⟨y, hy1, hy2, hy3⟩ := shortDual_holds D u c (hu.latT c)
    refine ⟨y, hy1, hy2, fun a => ?_⟩
    rw [hv, Ranks.N_zero]
    exact hy3 a)
  refine h1.trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
  have hNk : ((D.R.N 0 : ℕ) : ℝ) = D.R.k := by rw [Ranks.N_zero]
  rw [sum_natWeight_eq_colAbsShifted, detShift_eq_lamCol_last, hv, hNk, mul_div_cancel_left₀ _ (two_ne_zero)]
end Formalism.MainNotions.flipTwoThree
