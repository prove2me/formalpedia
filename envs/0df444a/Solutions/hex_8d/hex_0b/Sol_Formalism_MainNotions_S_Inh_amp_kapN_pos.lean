-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_kapN_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:43.991767+00:00
-- url     : https://prove2.me/submissions/2695cf1c-7fb6-4bd7-a6b9-804e19c77606

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_f3.hex_86.Thm_Formalism_MainNotions_S_Inh_amp_v_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (θ : ℝ) (hθ : 0 < θ) : 0 < kapN D θ ∧ kapN D θ ≠ ⊤ := by
  have hv := amp_v_pos D
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  unfold kapN
  rw [ENNReal.ofReal_pos]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hθ
end Formalism.MainNotions.S.Inh
