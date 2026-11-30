-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.p_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:41:10.617069+00:00
-- url     : https://prove2.me/submissions/b98fdebe-f915-4dcf-9953-a28fceddfbb0

import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_3a.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ofP
import Theorems.hex_2b.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frac_of_place
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) : (p : X.G.Kf) ≠ 0 := Rep.ne_zero X (frac_of_place X v) (Rep.ofP X)
end Formalism.MainNotions.FormalGroupSystem.Pf
