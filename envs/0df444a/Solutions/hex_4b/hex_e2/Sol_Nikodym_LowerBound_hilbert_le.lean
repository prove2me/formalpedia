-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:24:52.483628+00:00
-- url     : https://prove2.me/submissions/2dd1a7aa-5f79-47dd-9507-538166677b9c

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t ≤ (t + d).choose d := by
  rw [← finrank_restrictTotalDegree (K := K) (d := d) t]
  exact Submodule.finrank_map_le _ _
end Nikodym.LowerBound
