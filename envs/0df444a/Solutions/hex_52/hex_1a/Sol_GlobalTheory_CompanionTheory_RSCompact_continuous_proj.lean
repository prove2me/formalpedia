-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCompact.continuous_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:02.867315+00:00
-- url     : https://prove2.me/submissions/f59dd5f9-c776-4d7c-b00a-9781afd1c385

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_CompanionTheory_RSCompact_continuous_finAt
import Theorems.hex_8a.hex_b1.Thm_GroundTheory_Automorphic_Reduction_continuous_finAt
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact
namespace GlobalTheory.CompanionTheory.RSCompact
theorem _root_.solution (S : Finset Pl) : Continuous (proj S) :=
  continuous_pi fun v =>
    Continuous.subtype_mk ((continuous_finAt v.1).comp continuous_subtype_val) _
end GlobalTheory.CompanionTheory.RSCompact
