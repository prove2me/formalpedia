-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise422.exists_peano_submodel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:09.350158+00:00
-- url     : https://prove2.me/submissions/80453224-f234-476d-9ec6-490266c7f0d7

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Definitions.hex_d2.hex_c6.Def_Scott1980_Neighborhood_Exercise422

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise422
open Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {M : Type*} (zero : M) (succ : M → M)
namespace Scott1980.Neighborhood.Exercise422
theorem _root_.solution (hzero : ∀ n, zero ≠ succ n) (hinj : Function.Injective succ) :
    Nonempty (PeanoModel (Nat' zero succ)) :=
  ⟨peanoSub zero succ hzero hinj⟩
end Scott1980.Neighborhood.Exercise422
