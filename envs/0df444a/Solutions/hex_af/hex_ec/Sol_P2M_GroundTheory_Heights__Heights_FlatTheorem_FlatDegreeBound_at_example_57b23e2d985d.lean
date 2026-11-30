-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_at_example_57b23e2d985d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:17.042707+00:00
-- url     : https://prove2.me/submissions/51982013-d727-4530-8c06-67f0de78667c

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Theorems.hex_19.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_hypotheses_example_1c1a46abb888
import Theorems.hex_d4.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatDegreeBound
theorem _root_.solution (h : FlatDegreeBound.Statement) :
    |-((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ)))) +
        (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1| ≤
      ((1 : ℕ) : ℝ) * Real.log (rootDiscr (CyclotomicField 4 ℚ)) :=
  h ℚ (CyclotomicField 4 ℚ) 2 1 1 _ FlatDegreeBound.hypotheses_example
end FlatDegreeBound
end GroundTheory.Heights₂.Heights.FlatTheorem
