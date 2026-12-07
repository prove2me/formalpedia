-- Prove2me | solution 1 for Ad3.GP.coe_uR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:50.194111+00:00
-- url     : https://prove2.me/submissions/381f06df-5f80-4a16-af7d-aa92e8a1230f

import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_33.hex_1d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GaugeC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel RestrictedProduct
open Ad3 Ad3.GP
namespace Ad3.GP
theorem _root_.solution (a : (𝔸[ℚ])ˣ) : ((uR a : ℝˣ) : ℝ) = eR ((a : 𝔸[ℚ]).1 wR) := rfl
end Ad3.GP
