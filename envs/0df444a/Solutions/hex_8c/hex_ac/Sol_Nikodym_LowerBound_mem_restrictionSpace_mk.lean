-- Prove2me | solution 1 for Nikodym.LowerBound.mem_restrictionSpace_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:31:09.100926+00:00
-- url     : https://prove2.me/submissions/af54699f-3b1c-4557-b625-9604115ba1e4

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {f : MvPolynomial (Fin d) K} (hf : f.totalDegree ≤ t) :
    Ideal.Quotient.mk I f ∈ restrictionSpace I t :=
  Submodule.mem_map_of_mem (mem_restrictTotalDegree_iff.mpr hf)
end Nikodym.LowerBound
