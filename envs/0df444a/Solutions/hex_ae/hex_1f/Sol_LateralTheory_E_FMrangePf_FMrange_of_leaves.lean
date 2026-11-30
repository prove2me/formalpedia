-- Prove2me | solution 1 for LateralTheory.E.FMrangePf.FMrange_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:23.553204+00:00
-- url     : https://prove2.me/submissions/7ec80d43-40a4-4a32-9edf-0dd336a34641

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Theorems.hex_0f.hex_5a.Thm_LateralTheory_E_FMrangePf_RRsub_of
import Theorems.hex_b8.hex_f7.Thm_LateralTheory_E_FMrangePf_FMrange_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePf
namespace LateralTheory.E.FMrangePf
theorem _root_.solution (hI : IdemLift) (hQ : QcIdem) : FMrange :=
  FMrange_of (RRsub_of hI hQ)
end LateralTheory.E.FMrangePf
