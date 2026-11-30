-- Prove2me | solution 1 for GlobalTheory.SmoothConv.EntrySmoothAt.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:33:40.591541+00:00
-- url     : https://prove2.me/submissions/94b8e1fc-1002-483d-871b-3b7c2168147e

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary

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
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
variable {f g : P → Matrix (Fin n) (Fin n) ℂ} {x : P}
namespace GlobalTheory.SmoothConv
namespace EntrySmoothAt
theorem _root_.solution (hf : EntrySmoothAt f x) (hg : EntrySmoothAt g x) :
    EntrySmoothAt (fun y => f y - g y) x := fun i j => (hf i j).sub (hg i j)
end EntrySmoothAt
end GlobalTheory.SmoothConv
