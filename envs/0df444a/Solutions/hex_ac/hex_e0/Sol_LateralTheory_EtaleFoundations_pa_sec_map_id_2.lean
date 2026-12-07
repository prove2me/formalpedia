-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.pa_sec_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:58.554115+00:00
-- url     : https://prove2.me/submissions/67e08b91-438d-46bc-9591-24042958ecbc

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f0.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupAssocOfTwistedPairingExistsAssoc
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Definitions.hex_72.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairProductAssociative
import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_d2.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleCupProductNaturalInCoefficients
import Definitions.hex_0c.hex_2a.Def_Development_EtaleCohomology_TateTwists_EtaleCochainCupAssociativeOfPairing
import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
theorem solution {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (𝟙 F) x = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
