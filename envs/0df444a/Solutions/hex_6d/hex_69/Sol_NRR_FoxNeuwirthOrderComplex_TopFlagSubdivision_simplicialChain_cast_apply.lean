-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplicialChain_cast_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:02.527565+00:00
-- url     : https://prove2.me/submissions/a5cdaf3e-766e-46d5-ae4f-f5f13755a36e

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution {p d d' : Nat} (h : d = d')
    (f : SimplicialChain (ZMod p) p d) (w : Simplex p d') :
    (h ▸ f) w = f (h.symm ▸ w) := by
  subst h; rfl
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
