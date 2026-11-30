-- Prove2me | solution 1 for Nikodym.LowerBound.exists_repr_of_mem_restrictionSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:30:38.297108+00:00
-- url     : https://prove2.me/submissions/549f2702-61b9-4618-9f67-c9fb628c823f

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_ee.hex_86.Thm_Nikodym_LowerBound_mem_restrictionSpace_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {v : MvPolynomial (Fin d) K ⧸ I}
    (hv : v ∈ restrictionSpace I t) :
    ∃ f ∈ restrictTotalDegree (Fin d) K t, Ideal.Quotient.mk I f = v :=
  mem_restrictionSpace_iff.mp hv
end Nikodym.LowerBound
