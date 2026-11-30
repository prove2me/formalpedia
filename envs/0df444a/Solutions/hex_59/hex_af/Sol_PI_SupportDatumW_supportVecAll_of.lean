-- Prove2me | solution 1 for PI.SupportDatumW.supportVecAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:49.815766+00:00
-- url     : https://prove2.me/submissions/cc753630-0fad-4cc2-885f-9f74d7807e16

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development
import Theorems.hex_e3.hex_e2.Thm_PI_SupportDatumW_supportVec_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SupportDatumW
theorem _root_.solution (hL : LocStep) (hT : TopNe) : PI.SupportParts.SupportVecAll :=
  fun D => supportVec_of hL hT D
end PI.SupportDatumW
