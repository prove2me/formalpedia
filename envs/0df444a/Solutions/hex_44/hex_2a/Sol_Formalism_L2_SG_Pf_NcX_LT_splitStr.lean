-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LT.splitStr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:44.844483+00:00
-- url     : https://prove2.me/submissions/9cc74b43-36f0-44aa-a83e-0da220e7bd83

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
import Theorems.hex_3e.hex_c0.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_sigma_sq_of_cm
import Theorems.hex_60.hex_7c.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_exists_moved_of_cm
import Theorems.hex_c5.hex_99.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_main_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
namespace Formalism.L2.SG.Pf.NcX.LT
theorem _root_.solution : SplitStr := by
  intro F E _ _ _ _ _ σ v hCM hnf
  exact LtSplSPf.main_gen (Fv F v) σ (LtSplSPf.sigma_sq_of_cm σ hCM)
    (LtSplSPf.exists_moved_of_cm σ hCM) hCM.2.2.1 hnf
end Formalism.L2.SG.Pf.NcX.LT
