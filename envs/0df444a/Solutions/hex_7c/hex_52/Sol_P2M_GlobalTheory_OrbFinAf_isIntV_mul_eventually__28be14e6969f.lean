-- Prove2me | solution 1 for P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:20:25.56085+00:00
-- url     : https://prove2.me/submissions/9bd87fdc-99f7-4bc1-b2a6-68899e80fed0

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_OrbFinAf_isIntV_mul_eventually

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
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.OrbFinAf
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p),
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a b : Qv v ⊗[ℚ] G.C,
      IsIntV G v a → IsIntV G v b → IsIntV G v (a * b) :=
  fun _ _ G => isIntV_mul_eventually G
end GlobalTheory.OrbFinAf
