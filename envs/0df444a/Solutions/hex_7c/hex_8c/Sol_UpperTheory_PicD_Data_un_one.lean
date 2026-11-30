-- Prove2me | solution 1 for UpperTheory.PicD.Data.un_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:12:20.972333+00:00
-- url     : https://prove2.me/submissions/ea0978ff-2935-489a-bc59-ab80b55cb697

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
theorem _root_.solution {R : Type} [CommRing R] : P.un (1 : Rˣ) = 0 := map_zero (P.ι (CommRingCat.of R))
end UpperTheory.PicD.Data
