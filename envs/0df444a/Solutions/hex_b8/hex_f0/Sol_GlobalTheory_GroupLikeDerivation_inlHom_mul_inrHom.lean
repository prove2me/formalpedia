-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.inlHom_mul_inrHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:49.167894+00:00
-- url     : https://prove2.me/submissions/a3ac4461-ad7e-401a-84b2-ad6587d48499

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {R C A : Type} [CommRing R] [CommRing C] [Algebra R C] [CommRing A] [Bialgebra R A]
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution (f g : WithConv (A →ₗ[R] C)) :
    inlHom R C A f * inrHom R C A g = extProd f g := by
  change extProd f 1 * extProd 1 g = _
  rw [extProd_mul, mul_one, one_mul]
end GlobalTheory.GroupLikeDerivation
