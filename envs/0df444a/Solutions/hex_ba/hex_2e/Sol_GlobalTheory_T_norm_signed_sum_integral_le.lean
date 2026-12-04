-- Prove2me | solution 1 for GlobalTheory.T.norm_signed_sum_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:21.19993+00:00
-- url     : https://prove2.me/submissions/dc82ad93-4c0d-4dc6-891f-2c3ca57d4d10

import Mathlib
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Theorems.hex_1c.hex_4c.Thm_GlobalTheory_AltConv_norm_sum_altSign_integral_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (β : Lie E a → ℂ), ContDiff ℝ ∞ β →
    HasCompactSupport β → tsupport β ⊆ invSet E a → ∀ (m : ℕ) (R : ℝ), ∃ (c : ℝ) (Q : Set (Lie E a)),
    0 ≤ c ∧ IsCompact Q ∧ Q ⊆ invSet E a ∧ ∀ f : Lie E a → ℂ, ContinuousOn f (invSet E a) →
    ∀ F : ℝ, 0 ≤ F → (∀ w ∈ Q, ‖f w‖ ≤ F) →
    ∀ Y : Fin m → Matrix (Fin a) (Fin a) (Cinf E), (∀ i j, Y i * Y j = 0) → (∀ i, ‖toL (Y i)‖ ≤ R) →
    ‖∑ ε : Fin m → Bool, (GroundTheory.Automorphic.altSign ε : ℂ) *
        ∫ w, f (toL ((1 + GroundTheory.Automorphic.altPoint Y ε) * Matrix.of w)) * β w‖ ≤ c * F * ∏ i, ‖toL (Y i)‖ := by
  first | exact @GlobalTheory.AltConv.norm_sum_altSign_integral_le | exact GlobalTheory.AltConv.norm_sum_altSign_integral_le | (intros; apply GlobalTheory.AltConv.norm_sum_altSign_integral_le <;> assumption)
end _root_.GlobalTheory.T
