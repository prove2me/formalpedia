-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.kapRBase_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:54:00.086926+00:00
-- url     : https://prove2.me/submissions/45c3897e-ce9d-4868-acb7-bc7102c4d95d

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
import Theorems.hex_80.hex_7d.Thm_Formalism_MainNotions_Inhab_kapSharp_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D : D7} (X : DivX D) (h : D.what₂.Drows = 0) (hk : X.kapR D.what₂.embLL = 1) : DV.KapRBase X :=
  hk.trans (kapSharp_zero D h).symm
end Formalism.MainNotions.Inhab
