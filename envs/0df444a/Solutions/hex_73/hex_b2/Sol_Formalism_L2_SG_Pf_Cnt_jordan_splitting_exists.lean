-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.jordan_splitting_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:00:36.434368+00:00
-- url     : https://prove2.me/submissions/22c11bc0-dd84-43ee-a5d4-cd06bf519379

import Definitions.hex_de.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_VdEqVJof
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Theorems.hex_ab.hex_d4.Thm_Formalism_L2_SG_Pf_G1_jordan_exists
import Theorems.hex_cd.hex_00.Thm_Formalism_L2_SG_Pf_G1_vd_eq_vJof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : JordanExists := by
  intro K F V _ _ _ _ _ _ _ _ _ _ _ hK hF h hs
  exact ⟨fun X L hnd hL hLi 𝔭 h𝔭 => G1.jordan_exists hK hF hs X L hnd hL hLi 𝔭 h𝔭,
    fun L _ 𝔭 h𝔭 b a hJ => G1.vd_eq_vJof hK hF L 𝔭 h𝔭 b a hJ⟩
end Formalism.L2.SG.Pf.Cnt
