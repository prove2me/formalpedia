-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:46:06.12103+00:00
-- url     : https://prove2.me/submissions/6a7de400-e16b-4be2-a2ca-38fd98297c22

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX
import Definitions.hex_2d.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDifferentNormsX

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
namespace DifferentNorms
theorem _root_.solution (K E : Type) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] :
    rootDiscr K = (((discr K).natAbs : ℝ) ^ Module.finrank K E) ^
      ((Module.finrank ℚ E : ℝ)⁻¹) := by
  have hnE : Module.finrank ℚ E = Module.finrank ℚ K * Module.finrank K E :=
    (Module.finrank_mul_finrank ℚ K E).symm
  have hmpos : 0 < Module.finrank K E := Module.finrank_pos
  have h0 : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  have habsK : ((|discr K| : ℤ) : ℝ) = ((discr K).natAbs : ℝ) := (Nat.cast_natAbs _).symm
  rw [rootDiscr_def, habsK, hnE, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  push_cast
  field_simp
end DifferentNorms
end GroundTheory.Heights₂.Heights.FlatTheorem
