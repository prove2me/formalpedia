-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.pushforward_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:48.35385+00:00
-- url     : https://prove2.me/submissions/5c550b50-8229-4b44-8968-5d51d80fb084

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section

/-! The literal public-seed state and the finite retained-transcript interface.
All classical flags are actual orthogonal Hilbert blocks. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E C : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype K]

theorem solution (h : Z → K) (ω : Z → HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (k : K) : Positive (pushforward h ω k) := by
  classical
  unfold pushforward Positive
  rw [map_sum]
  apply ContinuousLinearMap.isPositive_sum
  intro z _
  split_ifs
  · exact hω z
  · exact ContinuousLinearMap.isPositive_zero
