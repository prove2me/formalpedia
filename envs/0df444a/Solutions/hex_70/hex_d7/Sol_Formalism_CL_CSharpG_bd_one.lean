-- Prove2me | solution 1 for Formalism.CL.CSharpG.bd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:26:01.393283+00:00
-- url     : https://prove2.me/submissions/26018bc5-829f-43cf-ac9c-7528f06fcf2c

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_45.hex_71.Thm_Formalism_CL_CSharpG_one_lt_p
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos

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
theorem _root_.solution {α : ℝ} (hα : 0 ≤ α) : Bd p α 0 1 := by
  intro b
  rw [coeff_one]
  split_ifs
  · rw [norm_one]
    exact Real.one_le_rpow one_lt_p.le (add_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) le_rfl)
  · rw [norm_zero]; exact (rp_pos _).le
end Formalism.CL.CSharpG
