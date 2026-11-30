-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.sg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:27.807316+00:00
-- url     : https://prove2.me/submissions/af0390d1-a0c9-49fb-afb8-f3977d0f8ac9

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
theorem _root_.solution : sg 1 = -1 := by simp [sg]
end GlobalTheory.EtC.CupSpec
