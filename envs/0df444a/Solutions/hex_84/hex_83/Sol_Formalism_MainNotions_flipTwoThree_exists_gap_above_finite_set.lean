-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_gap_above_finite_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:54.018703+00:00
-- url     : https://prove2.me/submissions/43390e5f-d440-4137-9e19-6cadc51d60ca

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr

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
open Module
open scoped InnerProductSpace Matrix
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (S : Set ℝ) (hS : S.Finite) (R : ℝ) : ∃ ε > 0, ∀ r ∈ S, r < R + ε → r ≤ R := by
  have hfin : (S ∩ {r | R < r}).Finite := hS.subset Set.inter_subset_left
  have hopen : IsOpen (S ∩ {r | R < r})ᶜ := hfin.isClosed.isOpen_compl
  have hR : R ∈ (S ∩ {r | R < r})ᶜ := fun h => lt_irrefl R h.2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen R hR
  refine ⟨ε, hε, fun r hr hlt => ?_⟩
  by_contra hc
  have hc' : R < r := not_le.mp hc
  have : r ∈ Metric.ball R ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  exact hb this ⟨hr, hc'⟩
end Formalism.MainNotions.flipTwoThree
