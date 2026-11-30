-- Prove2me | solution 1 for Spinor.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:43.909751+00:00
-- url     : https://prove2.me/submissions/5245868e-3c6f-4fbe-b051-7966415666bc

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    spinRepresentation Q x ≠ 1 := by
  intro hspin
  have hAlgInj : Function.Injective (algebraMap R (CliffordAlgebra Q)) := by
    intro a b hab
    have hab' : algebraMap R (ExteriorAlgebra R M) a = algebraMap R (ExteriorAlgebra R M) b := by
      simpa [CliffordAlgebra.equivExterior] using congrArg (CliffordAlgebra.equivExterior Q) hab
    exact (ExteriorAlgebra.algebraMap_leftInverse (R := R) M).injective hab'
  apply hr
  apply hAlgInj
  calc
    algebraMap R (CliffordAlgebra Q) r = (x : CliffordAlgebra Q) := hx.symm
    _ = ((1 : spinGroup Q) : CliffordAlgebra Q) := by
      exact congrArg (fun y : spinGroup Q => (y : CliffordAlgebra Q))
        ((spinRepresentation_eq_one_iff (Q := Q) x).mp hspin)
    _ = algebraMap R (CliffordAlgebra Q) 1 := rfl
end Spinor
