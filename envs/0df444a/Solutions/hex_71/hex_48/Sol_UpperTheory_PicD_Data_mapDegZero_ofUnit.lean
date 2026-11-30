-- Prove2me | solution 1 for UpperTheory.PicD.Data.mapDegZero_ofUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:04.606698+00:00
-- url     : https://prove2.me/submissions/1bdcf45a-3972-492e-a624-e8687be8392f

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
open UpperTheory UpperTheory.PicD
open UpperTheory.PicD.Data
variable (P : Data)
namespace UpperTheory.PicD.Data
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    P.r0 f (P.un u) = P.un (Units.map f.toMonoidHom u) :=
  P.ι_nat (CommRingCat.ofHom f) u
end UpperTheory.PicD.Data
