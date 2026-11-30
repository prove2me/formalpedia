-- Prove2me | solution 1 for Formalism.L2.Th1.GD.JL.fourth_root_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:34.099851+00:00
-- url     : https://prove2.me/submissions/da5e5fae-0ed6-4860-a65b-b52fed59c8e8

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.JL
namespace Formalism.L2.Th1.GD.JL
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] (c : K)
    (h : c ^ 4 ∈ unitBall K) : c ∈ unitBall K := by
  change ‖c‖ ≤ 1
  have h' : ‖c ^ 4‖ ≤ 1 := h
  rw [norm_pow] at h'
  exact (pow_le_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 h'
end Formalism.L2.Th1.GD.JL
