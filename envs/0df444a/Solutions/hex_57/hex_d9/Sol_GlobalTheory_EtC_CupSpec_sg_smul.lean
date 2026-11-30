-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.sg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:40.283906+00:00
-- url     : https://prove2.me/submissions/6c239f7c-99de-4fa7-9255-641d4b2de44f

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {A : Type*} [AddCommGroup A] (j : ℤ) (a : A) : j.negOnePow • a = sg j • a := rfl
end GlobalTheory.EtC.CupSpec
