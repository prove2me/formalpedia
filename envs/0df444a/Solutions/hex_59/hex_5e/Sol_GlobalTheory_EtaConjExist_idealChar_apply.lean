-- Prove2me | solution 1 for GlobalTheory.EtaConjExist.idealChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:18.223311+00:00
-- url     : https://prove2.me/submissions/2a3c2f0c-1864-49d8-9285-960254685319

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaConjExist
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.EtaConjExist
theorem _root_.solution (c : HeightOneSpectrum (𝓞 L) → ℂˣ) (a : Ideles L) :
    idealChar c a = ∏ᶠ v, c v ^ (-WithZero.log (Valued.v ((a : AdeleRing (𝓞 L) L).2 v))) := rfl
end GlobalTheory.EtaConjExist
