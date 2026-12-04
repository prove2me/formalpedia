-- Prove2me | solution 1 for GlobalTheory.EtaProduct.mult_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:06:56.640182+00:00
-- url     : https://prove2.me/submissions/46358739-21b0-4180-823b-5a3ec9a69911

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.EtaProduct
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) {A B : Ideal (𝓞 E)} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    multiplicity Q.asIdeal (A * B) = multiplicity Q.asIdeal A + multiplicity Q.asIdeal B :=
  multiplicity_mul Q.prime (FiniteMultiplicity.of_prime_left Q.prime (mul_ne_zero hA hB))
end GlobalTheory.EtaProduct
