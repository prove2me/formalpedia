-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.tail_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:10.820621+00:00
-- url     : https://prove2.me/submissions/de660033-08aa-41c7-b4f5-e7833d4800be

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_db.hex_ec.Thm_Formalism_MainNotions_TestSideCounting_tail_step
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {k : ℕ} (f g : Fin k → ℕ)
    (h : ∀ n, (∑ c : Fin k with n ≤ c.val, f c) = ∑ c : Fin k with n ≤ c.val, g c) : f = g := by
  funext c
  have h1 := h c.val
  have h2 := h (c.val + 1)
  rw [tail_step f c.val c.isLt, tail_step g c.val c.isLt, h2] at h1
  exact Nat.add_right_cancel h1
end Formalism.MainNotions.TestSideCounting
