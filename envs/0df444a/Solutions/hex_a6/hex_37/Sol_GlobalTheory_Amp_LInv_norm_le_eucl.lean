-- Prove2me | solution 1 for GlobalTheory.Amp.LInv.norm_le_eucl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:25:25.083778+00:00
-- url     : https://prove2.me/submissions/c068acfe-7c68-4f36-812c-0d8f3bed9d73

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}
namespace GlobalTheory.Amp.LInv
theorem _root_.solution {N : ℕ} (v : Fin N → ℂ) (i : Fin N) : ‖v i‖ ≤ eucl v := by
  unfold Formalism.MainNotions.S.eucl
  rw [show ‖v i‖ = Real.sqrt (Complex.normSq (v i)) by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))
end GlobalTheory.Amp.LInv
