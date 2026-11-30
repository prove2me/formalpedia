-- Prove2me | solution 1 for GlobalTheory.T.siegel_imag_inverse_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:12.980089+00:00
-- url     : https://prove2.me/submissions/786f432e-fb1e-4eb8-a573-dbc008a1fcf1

import Mathlib
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentity
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentityStatement
import Theorems.hex_e1.hex_fd.Thm_GlobalTheory_siegel_im_inv_transpose_mul_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T),
    ((T.map fun t => (t.im : ℂ))⁻¹)ᵀ * ((2 : ℂ) • T.map fun t => (t.im : ℂ)) = 2 := by
  first | exact @GlobalTheory.siegel_im_inv_transpose_mul_two | exact GlobalTheory.siegel_im_inv_transpose_mul_two | (intros; apply GlobalTheory.siegel_im_inv_transpose_mul_two <;> assumption)
end _root_.GlobalTheory.T
