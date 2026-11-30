-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Fin.coneMeas_ne_zero_and_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:59:03.6555+00:00
-- url     : https://prove2.me/submissions/44eccbd3-0a30-4a0c-8b44-69e83e5dae1d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_31.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpenStatement
import Definitions.hex_73.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFinite
import Theorems.hex_01.hex_3c.Thm_GlobalTheory_CompanionTheory_ConeHaar_Fin_coneMeas_ne_zero
import Theorems.hex_8b.hex_0f.Thm_GlobalTheory_CompanionTheory_ConeHaar_Fin_coneMeas_lt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Fin
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Fin
theorem _root_.solution : ∀ n : ℕ, coneMeas n ≠ 0 ∧ ∀ C : Set (Fin n × Fin n → ℝ), IsCompact C →
    C ⊆ PositivityTheory.RgBcC.cone n → coneMeas n C < ⊤ :=
  fun _ => ⟨coneMeas_ne_zero, coneMeas_lt_top⟩
end GlobalTheory.CompanionTheory.ConeHaar.Fin
