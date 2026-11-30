-- Prove2me | solution 1 for Formalism.CL.CSharpG.TT_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:47:32.70557+00:00
-- url     : https://prove2.me/submissions/38399404-1763-4955-9577-c586cbe28ea8

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos
import Theorems.hex_9a.hex_b7.Thm_Formalism_CL_CSharpG_norm_p_inv
import Theorems.hex_70.hex_2c.Thm_Formalism_CL_CSharpG_km1
import Theorems.hex_7d.hex_a7.Thm_Formalism_CL_CSharpG_alphaN
import Theorems.hex_37.hex_c7.Thm_Formalism_CL_CSharpG_TT_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g : ℕ) : Bd p (1 / (p:ℝ) ^ g) (-((p - 1 : ℕ) : ℝ)) (TT p g) := by
  intro b; rw [TT_coeff]; split_ifs with h
  · subst h; rw [norm_p_inv, alphaN, km1]
    rw [show (p:ℝ) + -((p:ℝ) - 1) = 1 by ring, Real.rpow_one]
  · rw [norm_zero]; exact (rp_pos _).le
end Formalism.CL.CSharpG
