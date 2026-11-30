-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:21:45.588132+00:00
-- url     : https://prove2.me/submissions/843b7d6f-9202-491f-9740-c3c5a1669a3f

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_07.hex_d6.Thm_Nikodym_LowerBound_restrictionSpace_mono

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {s t : ℕ} (h : s ≤ t) : hilbert I s ≤ hilbert I t :=
  Submodule.finrank_mono (restrictionSpace_mono h)
end Nikodym.LowerBound
