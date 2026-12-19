-- Prove2me | solution 1 for UpperTheory.Lit.Mix.twoAt_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:15:40.036422+00:00
-- url     : https://prove2.me/submissions/11b24364-48a8-4c65-8802-4c36fbadf3b5

import Mathlib
import Definitions.hex_22.hex_75.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MultiAt
import Definitions.hex_2d.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ThmBChar0
import Definitions.hex_2c.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TwoAtCharZero
import Theorems.hex_2d.hex_74.Thm_PositivityTheory_RgUd_bern


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL NumberField IsDedekindDomain
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Mix
namespace UpperTheory.Lit.Mix
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] :
    TwoAt k :=
  PositivityTheory.RgUd.bern k
end UpperTheory.Lit.Mix
