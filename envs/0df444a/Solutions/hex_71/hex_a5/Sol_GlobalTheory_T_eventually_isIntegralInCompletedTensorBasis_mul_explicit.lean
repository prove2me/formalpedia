-- Prove2me | solution 1 for GlobalTheory.T.eventually_isIntegralInCompletedTensorBasis_mul_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:11.279135+00:00
-- url     : https://prove2.me/submissions/8c10431e-ed31-45ac-87b2-54233b2760c8

import Mathlib
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
import Theorems.hex_7c.hex_52.Thm_P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a b : Qv v ⊗[ℚ] G.C, IsIntV G v a → IsIntV G v b → IsIntV G v (a * b) := by
  first | (exact @GlobalTheory.OrbFinAf.isIntV_mul_eventually') | (exact GlobalTheory.OrbFinAf.isIntV_mul_eventually') | (intros; apply GlobalTheory.OrbFinAf.isIntV_mul_eventually' <;> assumption)
end _root_.GlobalTheory.T
