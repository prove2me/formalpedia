-- Prove2me | solution 1 for GlobalTheory.HomCovolume.det_map_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:26.729777+00:00
-- url     : https://prove2.me/submissions/022900e2-fff0-49cb-85af-5c08a2e1239c

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HomCovolume
theorem _root_.solution {j : ℕ} {P : Matrix (Fin j) (Fin j) E} (hP : P.det ≠ 0) (w : InfinitePlace E) :
    (P.map w.embedding).det ≠ 0 := by
  have e := RingHom.map_det w.embedding P
  rw [RingHom.mapMatrix_apply] at e
  rw [← e]
  exact (map_ne_zero _).mpr hP
end GlobalTheory.HomCovolume
