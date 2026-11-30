-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_translate_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:05:03.583282+00:00
-- url     : https://prove2.me/submissions/ac86d520-7236-422e-beb8-3c63b6a0c0d7

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_89.hex_87.Thm_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) (g : MvPolynomial (Fin d) K) :
    (translate x g).totalDegree ≤ g.totalDegree := by
  rw [translate_apply]
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (fun i ↦ (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le) g
end Nikodym.LowerBound
