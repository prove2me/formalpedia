-- Prove2me | solution 1 for GlobalTheory.SignRenumber.stdSign_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:31.034603+00:00
-- url     : https://prove2.me/submissions/391263ed-6eff-4459-b346-62cc811aa8ba

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignKeyTrueLtFalse
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_SignRenumber_signCount_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SignRenumber
namespace GlobalTheory.SignRenumber
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) :
    stdSign (ε ∘ s) = stdSign ε := by
  funext i
  unfold stdSign
  rw [signCount_comp]
end GlobalTheory.SignRenumber
