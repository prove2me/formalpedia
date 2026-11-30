-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.zeroSimplex_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:56.804588+00:00
-- url     : https://prove2.me/submissions/4328a3bb-fa69-4387-bdda-a4602cf69c78

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution (p : Nat) :
    Nonempty (Simplex p 0) := by
  exact ⟨Simplex.ofCell ⟨1, ∅⟩⟩
end NRR.FoxNeuwirthOrderComplex
