-- Prove2me | solution 1 for Formalism.CL.CSharpG.E_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:28:21.835991+00:00
-- url     : https://prove2.me/submissions/63725a98-8c10-42fd-ad0a-ebd2335be820

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_53.hex_01.Thm_Formalism_CL_CSharpG_p_pos
import Theorems.hex_d2.hex_a4.Thm_Formalism_CL_CSharpG_bd_pow
import Theorems.hex_5b.hex_a4.Thm_Formalism_CL_CSharpG_bd_sub
import Theorems.hex_0d.hex_4f.Thm_Formalism_CL_CSharpG_hfacts
import Theorems.hex_33.hex_1d.Thm_Formalism_CL_CSharpG_level
import Theorems.hex_71.hex_5b.Thm_Formalism_CL_CSharpG_TT_bd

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
theorem _root_.solution (g n : ℕ) :
    Bd p (1 / (p:ℝ) ^ g) (n * -((p - 1 : ℕ) : ℝ)) (hh p g ^ n - TT p g ^ n) := by
  have H := hfacts (level (p := p) g)
  have hα : 0 ≤ 1 / (p : ℝ) ^ g := by have := pow_pos (p_pos (p := p)) g; positivity
  exact bd_sub (bd_pow hα H.bd n) (bd_pow hα (TT_bd g) n)
end Formalism.CL.CSharpG
