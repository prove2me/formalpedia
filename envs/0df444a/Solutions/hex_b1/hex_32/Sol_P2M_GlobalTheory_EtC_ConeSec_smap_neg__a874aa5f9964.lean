-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_ConeSec_smap_neg__a874aa5f9964
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:32.561043+00:00
-- url     : https://prove2.me/submissions/92c3b956-0f90-45af-a617-5fe9247420a9

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeLocallyExactOfComponentSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeSec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ConeSec
theorem _root_.solution {F G : Shv R} (a : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map a (-x) = -Sec.map a x := (a.hom.app (op U)).hom.map_neg x
end GlobalTheory.EtC.ConeSec
