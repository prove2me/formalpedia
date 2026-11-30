-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_proof_04245c4a8c20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:14:55.456205+00:00
-- url     : https://prove2.me/submissions/cba654a8-c57e-4a65-b125-d968ede4ec43

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX
import Theorems.hex_f1.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_one_le_rootDiscr_0c7c85327be0
import Theorems.hex_a6.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatDegreeBound
theorem _root_.solution : FlatDegreeBound.Statement := by
  intro K E _ _ _ _ _ p q logΩ c hc
  subst hc
  have h1 := FlatDegreeBound.one_le_rootDiscr K
  have h2 := FlatDegreeBound.rootDiscr_le_rootDiscr K E
  have hlK : 0 ≤ Real.log (rootDiscr K) := Real.log_nonneg h1
  have hlKE : Real.log (rootDiscr K) ≤ Real.log (rootDiscr E) :=
    Real.log_le_log (by linarith) h2
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ha := mul_nonneg hq hlK
  have hb := mul_nonneg hq (sub_nonneg.mpr hlKE)
  rw [abs_le]
  constructor <;> nlinarith
end FlatDegreeBound
end GroundTheory.Heights₂.Heights.FlatTheorem
