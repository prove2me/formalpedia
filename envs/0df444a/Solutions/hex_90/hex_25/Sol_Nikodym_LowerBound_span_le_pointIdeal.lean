-- Prove2me | solution 1 for Nikodym.LowerBound.span_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:08:28.272012+00:00
-- url     : https://prove2.me/submissions/61850424-8731-4009-945e-a383972fdf36

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_2a.hex_7d.Thm_Nikodym_LowerBound_X_sub_C_mem_pointIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) :
    Ideal.span (Set.range fun i ↦ (X i - C (x i) : MvPolynomial (Fin d) K)) ≤ pointIdeal x := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact X_sub_C_mem_pointIdeal x i
end Nikodym.LowerBound
