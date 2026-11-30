-- Prove2me | solution 1 for Nikodym.LowerBound.mk_mem_restrictionSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:55.137411+00:00
-- url     : https://prove2.me/submissions/0f0f3dfd-8e5a-479a-9b03-77da8d3f66cc

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {f : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) :
    Ideal.Quotient.mk I f ∈ restrictionSpace I t :=
  Submodule.mem_map_of_mem hf
end Nikodym.LowerBound
