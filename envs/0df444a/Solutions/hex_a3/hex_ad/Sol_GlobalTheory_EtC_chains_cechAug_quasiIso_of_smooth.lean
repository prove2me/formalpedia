-- Prove2me | solution 1 for GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:56:43.923057+00:00
-- url     : https://prove2.me/submissions/cbc938e9-2521-40a0-aa91-6c1523d50bc1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveEtaleLocallyHasSectionsStatement
import Definitions.hex_14.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjective
import Theorems.hex_37.hex_35.Thm_GlobalTheory_T_quasiIso_cechNerveChains_of_etaleLocallySurjective
import Theorems.hex_aa.hex_d3.Thm_GlobalTheory_T_smooth_surjective_etale_locally_has_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X)
    [Smooth f] [Surjective f] : QuasiIso ((chains R).map (cechAug f)) :=
  GlobalTheory.T.quasiIso_cechNerveChains_of_etaleLocallySurjective R (yoneda.map f) (fun U y => GlobalTheory.T.smooth_surjective_etale_locally_has_sections f U y)
end GlobalTheory.EtC
