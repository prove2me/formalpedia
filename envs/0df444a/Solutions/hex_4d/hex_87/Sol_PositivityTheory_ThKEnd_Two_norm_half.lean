-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.norm_half
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:39.944986+00:00
-- url     : https://prove2.me/submissions/efbe77f3-3044-451c-8a60-80054ab8bddf

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
private theorem max_a3b_norm_half {x : (w : InfinitePlace K) → w.Completion}
    (hu : 2 * x = 1) (w : InfinitePlace K) : ‖x w‖ = 1 / 2 := by
  have htwo : ‖(2 : w.Completion)‖ = 2 := by
    have h := (InfinitePlace.Completion.isometry_extensionEmbedding w).dist_eq
      (2 : w.Completion) 0
    simp only [map_ofNat, map_zero, dist_zero_right] at h
    norm_num at h
    exact h.symm
  have hw : (2 : w.Completion) * x w = 1 := congrFun hu w
  have hn := congrArg norm hw
  rw [norm_mul, htwo, norm_one] at hn
  linarith

theorem solution {u : (AdeleRing (𝓞 K) K)ˣ} (hu : 2 * pI K (u⁻¹).1 = 1) (w : InfinitePlace K) : ‖pI K (u⁻¹).1 w‖ = 1 / 2 := by
  exact max_a3b_norm_half hu w
