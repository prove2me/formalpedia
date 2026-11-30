-- Prove2me | solution 1 for N4Code.n3_class1_equiv_155
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:37.466237+00:00
-- url     : https://prove2.me/submissions/0fb1f7fe-631e-407b-90d2-d4cb714e5231

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_eb.hex_12.Thm_N4Code_equiv_1xx_of_counts
import Theorems.hex_96.hex_fa.Thm_N4Code_n3_class1_types_155
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h5 : count C 5 = 2) :
    Equivalent C code155 :=
  equiv_1xx_of_counts C col5 5 (fun c hc => (colVal_eq_five_iff_col5 c).mp hc) (by decide) (by norm_num) h1 h5 (n3_class1_types_155 C h h1 h5)
end N4Code
