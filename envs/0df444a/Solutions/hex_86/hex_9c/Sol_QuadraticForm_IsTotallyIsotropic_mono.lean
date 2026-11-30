-- Prove2me | solution 1 for QuadraticForm.IsTotallyIsotropic.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:59.906562+00:00
-- url     : https://prove2.me/submissions/fbb48621-2712-4eae-9a9c-c0698fde9956

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic

set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace QuadraticForm
namespace IsTotallyIsotropic
theorem _root_.solution {Q : QuadraticForm R M} {W U : Submodule R M}
    (hU : Q.IsTotallyIsotropic U) (hWU : W ≤ U) :
    Q.IsTotallyIsotropic W := by
  intro x
  exact hU ⟨x, hWU x.property⟩
end IsTotallyIsotropic
end QuadraticForm
