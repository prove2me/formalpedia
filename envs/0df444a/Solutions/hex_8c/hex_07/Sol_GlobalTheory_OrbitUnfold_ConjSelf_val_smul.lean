-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.ConjSelf.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:56.70688+00:00
-- url     : https://prove2.me/submissions/19632d42-baee-497e-9382-3bdc4601283b

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.OrbitUnfold.ConjSelf
theorem _root_.solution (η : Γ) (γ : ConjSelf Γ) : val (η • γ) = η * val γ * η⁻¹ := rfl
end GlobalTheory.OrbitUnfold.ConjSelf
