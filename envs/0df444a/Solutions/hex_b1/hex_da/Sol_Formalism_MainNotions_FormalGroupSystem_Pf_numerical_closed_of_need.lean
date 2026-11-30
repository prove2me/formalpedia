-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.numerical_closed_of_need
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:40.390153+00:00
-- url     : https://prove2.me/submissions/3dfca959-8312-4899-8640-16131908d32c

import Definitions.hex_e4.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcModsub
import Definitions.hex_4d.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalClosedOfNeed
import Theorems.hex_0e.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_need_of
import Theorems.hex_12.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmtNumE_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h : nc_Need2 C₀) : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform :=
  stmtNumE_of C₀ (nc_need_of C₀ h)
end Formalism.MainNotions.FormalGroupSystem.Pf
