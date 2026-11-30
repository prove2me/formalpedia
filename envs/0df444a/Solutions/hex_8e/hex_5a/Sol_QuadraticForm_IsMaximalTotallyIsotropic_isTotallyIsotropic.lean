-- Prove2me | solution 1 for QuadraticForm.IsMaximalTotallyIsotropic.isTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:46.001885+00:00
-- url     : https://prove2.me/submissions/4161fe03-bbef-49e0-a3b6-a97d0bc5c485

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic

set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace QuadraticForm
namespace IsMaximalTotallyIsotropic
theorem _root_.solution {Q : QuadraticForm R M} {W : Submodule R M}
    (hW : Q.IsMaximalTotallyIsotropic W) :
    Q.IsTotallyIsotropic W :=
  hW.1
end IsMaximalTotallyIsotropic
end QuadraticForm
