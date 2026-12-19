-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.brRep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:43.654451+00:00
-- url     : https://prove2.me/submissions/d3952fbb-7de7-49a0-b5ef-c751fa8a9f0c

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Definitions.hex_16.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_BrRepHolds
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.BrRep := by
  intro E _ _ _ a π₀
  refine ⟨UpperTheory.V.Cm.ofRep π₀, ?_⟩
  change (π₀.carrier.map (UpperTheory.V.Cm.ofCusp E a)).map _ = _
  rw [← Submodule.map_comp]
  rfl
end UpperTheory.V.KernelIndexFullLattice
