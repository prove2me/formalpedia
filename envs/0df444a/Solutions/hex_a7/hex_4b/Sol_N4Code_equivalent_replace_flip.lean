-- Prove2me | solution 1 for N4Code.equivalent_replace_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:48.331295+00:00
-- url     : https://prove2.me/submissions/decec26a-478b-4a38-837b-4b0057fd4cc4

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) :
    Equivalent C (replaceColumn C t (flipCol (C t))) := by
  refine ⟨Equiv.refl (Fin 4), Equiv.refl (Fin n), fun u => u = t, ?_⟩
  intro u
  by_cases hu : u = t
  · subst u
    simp [replaceColumn]
    change flipCol (C t) = flipCol (C t)
    rfl
  · simp [replaceColumn, hu]
    change C u = C u
    rfl
end N4Code
