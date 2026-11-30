-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_w___le_c71086b4fcd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:46.186942+00:00
-- url     : https://prove2.me/submissions/2e71295d-eb37-46d0-96c4-ee00611325e8

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_f2.hex_1e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__nonneg_6e3082cd7a74
import Theorems.hex_5e.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_n_ge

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
theorem _root_.solution : L.sc.w'' D.R.n ≤ L.sc.b' := by
  unfold Scale.w''
  exact div_le_self nd_b'_nonneg (one_le_mul_of_one_le_of_one_le nd_x_ge nd_n_ge)
end Formalism.MainNotions.FormalGroupSystem.Pf
