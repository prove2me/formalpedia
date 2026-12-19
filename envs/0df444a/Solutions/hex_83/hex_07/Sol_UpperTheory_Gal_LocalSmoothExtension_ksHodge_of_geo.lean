-- Prove2me | solution 1 for UpperTheory.Gal.LocalSmoothExtension.ksHodge_of_geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:34:47.379041+00:00
-- url     : https://prove2.me/submissions/d4b44c1f-2b45-4724-9255-d39c1f767727

import Mathlib
import Definitions.hex_00.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HodgeTraceOfLefschetzAndGroupSide
import Definitions.hex_80.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_DefiniteTraceForms_WeightedCountDefiniteUnitary
import Definitions.hex_00.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_KsHodgeOfGeo
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_1b.hex_27.Thm_GlobalTheory_LKDef_trace_definite_forms_identity
import Theorems.hex_54.hex_97.Thm_UpperTheory_Gal_Cnt_trace_definite_forms_identity
import Theorems.hex_e9.hex_88.Thm_UpperTheory_Gal_Cnt_weighted_count_definite_unitary
import Theorems.hex_cd.hex_01.Thm_UpperTheory_Gal_LocalSmoothExtension_ksHodge_of_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocalSmoothExtension
namespace UpperTheory.Gal.LocalSmoothExtension
theorem _root_.solution (hW : HolomorphicLefschetzFormula) (hF : FixK) : UpperTheory.Gal.Int.Geo.KSHodge :=
  ksHodge_of_inputs hW hF UpperTheory.Gal.Cnt.weighted_count_definite_unitary UpperTheory.Gal.Cnt.trace_definite_forms_identity
end UpperTheory.Gal.LocalSmoothExtension
