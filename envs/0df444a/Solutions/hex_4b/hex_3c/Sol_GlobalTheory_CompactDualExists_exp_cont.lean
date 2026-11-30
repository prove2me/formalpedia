-- Prove2me | solution 1 for GlobalTheory.CompactDualExists.exp_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:30.592132+00:00
-- url     : https://prove2.me/submissions/6073c1f1-b3ec-4552-b44b-03f1fc17d8a0

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualExists
namespace GlobalTheory.CompactDualExists
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  letI := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (n := n) (R := ℚ) (α := ℂ)
  exact @NormedSpace.exp_continuous (Matrix n n ℂ) _ _
    (inferInstanceAs (CompleteSpace (n → n → ℂ)))
end GlobalTheory.CompactDualExists
