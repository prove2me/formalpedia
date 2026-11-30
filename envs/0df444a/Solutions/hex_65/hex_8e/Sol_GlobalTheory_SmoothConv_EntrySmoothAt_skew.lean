-- Prove2me | solution 1 for GlobalTheory.SmoothConv.EntrySmoothAt.skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:18.880067+00:00
-- url     : https://prove2.me/submissions/a10e5433-d1bd-45bd-83e0-c392db746ff4

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_72.hex_57.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_sub
import Theorems.hex_17.hex_1f.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable {n : ℕ} (ε : Fin n → Bool)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → Matrix (Fin n) (Fin n) ℂ} {x : P}
namespace GlobalTheory.SmoothConv
namespace EntrySmoothAt
theorem _root_.solution (hf : EntrySmoothAt f x) : EntrySmoothAt (fun y => skew ε (f y)) x :=
  (hf.sub (hf.adj ε)).smul _
end EntrySmoothAt
end GlobalTheory.SmoothConv
