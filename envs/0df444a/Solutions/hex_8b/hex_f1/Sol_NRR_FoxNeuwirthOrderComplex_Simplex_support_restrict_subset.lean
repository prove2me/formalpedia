-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Simplex.support_restrict_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:36.667148+00:00
-- url     : https://prove2.me/submissions/362267f2-d95e-45af-9c59-470805d8417b

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
namespace NRR.FoxNeuwirthOrderComplex.Simplex
theorem _root_.solution
    (s : Simplex p d) (f : FaceMap m d) :
    (s.restrict f).support ⊆ s.support := by
  intro c hc
  rcases (mem_support_iff (s.restrict f) c).1 hc with ⟨i, hi⟩
  exact (mem_support_iff s c).2 ⟨f i, hi⟩
end NRR.FoxNeuwirthOrderComplex.Simplex
