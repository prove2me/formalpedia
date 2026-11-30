-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_slab_squeezed_between_balls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:11.394318+00:00
-- url     : https://prove2.me/submissions/6f78cf6b-0142-4faa-bb39-a20bcabd41d3

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSlabSqueezedBetweenBalls
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_bc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSlabSqueezedBetweenBallsStatement
import Theorems.hex_08.hex_d4.Thm_GlobalTheory_IwConst_slab_squeeze


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), IsCut ε S E → ∀ ρ η : ℝ, 0 < ρ → ρ ≤ 1 / 8 → 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ r : ℝ, 0 < r → r < t → ∀ k : Formalism.REAL.UJ ε, nrm (uMat k - 1) < t → crd E (uMat k - 1) = 0 → ∀ l ∈ S, (l ∈ hsBall ε (r / (1 + η)) → l * k ∈ slab ε E ρ r) ∧ (l * k ∈ slab ε E ρ r → l ∈ hsBall ε ((1 + η) * r)) := by
  first | exact @GlobalTheory.IwConst.slab_squeeze | exact GlobalTheory.IwConst.slab_squeeze | (intros; apply GlobalTheory.IwConst.slab_squeeze <;> assumption)
end _root_.GlobalTheory.T
