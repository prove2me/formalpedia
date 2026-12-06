-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.natDegree_defect_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:26:33.077286+00:00
-- url     : https://prove2.me/submissions/e9ae9f2f-99e1-42a6-a8f4-7c2bc86a8aba

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_ba.hex_11.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_natDegree_Xm_pow
import Theorems.hex_db.hex_ba.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_natDegree_sS
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_44.hex_14.Thm_PositivityTheory_RgBcC_Bridge_natDegree_comp_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence
namespace PositivityTheory.Rg.BcB.CG.InfiniteConvergence
theorem _root_.solution (t : ℕ → ℂ) (m N : ℕ) (R : ℂ[X]) :
    (defect t m N R).natDegree ≤ R.natDegree + N := by
  rw [defect_eq]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases h0 : R.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0, C_comp, sub_self, mul_zero, natDegree_zero]; exact Nat.zero_le _
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_Xm_pow]
      have := natDegree_comp_sub_le R (R.natDegree - 1) (by omega)
      omega
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_sS t m N) _)
end PositivityTheory.Rg.BcB.CG.InfiniteConvergence
