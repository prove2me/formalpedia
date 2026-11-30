-- Prove2me | solution 1 for TDLC.Syntax.erase_elaborate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:27:27.389336+00:00
-- url     : https://prove2.me/submissions/7a9a62a0-6656-497c-9095-38e5e8944535

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
import Definitions.hex_5e.hex_af.Def_TDLC_Syntax
import Theorems.hex_cc.hex_c3.Thm_TDLC_Syntax_Lookup_index_variable
import Theorems.hex_f9.hex_5b.Thm_TDLC_Path_parity_ap
import Theorems.hex_8f.hex_ab.Thm_TDLC_Path_parity_concat
import Theorems.hex_49.hex_69.Thm_TDLC_Path_parity_inv
import Theorems.hex_cb.hex_85.Thm_TDLC_Path_parity_lEmbed
import Theorems.hex_54.hex_de.Thm_TDLC_bxor_false_left
import Theorems.hex_b8.hex_d6.Thm_TDLC_bxor_false_right
import Theorems.hex_0e.hex_1f.Thm_TDLC_bxor_self
attribute [local simp] TDLC.Path.parity_ap
attribute [local simp] TDLC.Path.parity_concat
attribute [local simp] TDLC.Path.parity_inv
attribute [local simp] TDLC.Path.parity_lEmbed
attribute [local simp] TDLC.bxor_false_left
attribute [local simp] TDLC.bxor_false_right
attribute [local simp] TDLC.bxor_self



set_option autoImplicit true
open TDLC TDLC.Syntax
namespace TDLC.Syntax
theorem _root_.solution (h : HasType Γ r a) : erase (elaborate h) = r := by
  induction h with
  | var h => exact congrArg Raw.var h.index_variable
  | app f x ihf ihx => simp only [elaborate, erase, ihf, ihx]
  | lam t ih => exact congrArg (Raw.lam _) ih
end TDLC.Syntax
