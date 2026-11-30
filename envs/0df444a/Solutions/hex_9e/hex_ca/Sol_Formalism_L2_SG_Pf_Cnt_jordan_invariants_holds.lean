-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.jordan_invariants_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:21:25.813157+00:00
-- url     : https://prove2.me/submissions/b7263ff7-7fbe-4e67-bc4e-a19db708bfcd

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanExists
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_c7.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanInvariantsHolds
import Theorems.hex_4f.hex_81.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_two_le_absNorm
import Theorems.hex_a3.hex_ca.Thm_Formalism_HermitianLattices_Ext_L3_vectorCountBounds_two_le_absNorm
import Theorems.hex_77.hex_57.Thm_Formalism_L2_SG_Pf_G2_card_pi_quot
import Theorems.hex_3d.hex_17.Thm_Formalism_L2_SG_Pf_G2_card_quot_smul_top_congr
import Theorems.hex_d5.hex_39.Thm_Formalism_L2_SG_Pf_G2_disc_equiv
import Theorems.hex_b9.hex_1f.Thm_Formalism_L2_SG_Pf_G2_two_le_absNorm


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
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.G2
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : JordanInv := by
  intro K F V V' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _hK hF h h' _hs _hs' X X' L L' hL hL' 𝔭 h𝔭 b a b' a'
    hJ hJ' hiso j
  obtain ⟨f⟩ := hiso
  obtain ⟨g⟩ := disc_equiv hF h𝔭 hL hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2
  obtain ⟨g'⟩ := disc_equiv hF h𝔭 hL' hJ'.1 hJ'.2.1 hJ'.2.2.1 hJ'.2.2.2.1 hJ'.2.2.2.2
  have hc := card_quot_smul_top_congr ((g.symm.trans f).trans g') (extP K 𝔭 ^ j)
  rw [card_pi_quot, card_pi_quot] at hc
  exact Nat.pow_right_injective (two_le_absNorm h𝔭) hc
end Formalism.L2.SG.Pf.Cnt
