-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ProperFace.ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:24:13.034701+00:00
-- url     : https://prove2.me/submissions/4f997c71-274f-4898-8aba-2ac0396765ce

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
namespace NRR.FoxNeuwirthOrderComplex
namespace ProperFace
theorem _root_.solution {a b : BarredPermutation p} (h : ProperFace a b) :
    a ≠ b := by
  intro hab
  subst b
  exact (Nat.lt_irrefl _ h.2)
end ProperFace
end NRR.FoxNeuwirthOrderComplex
