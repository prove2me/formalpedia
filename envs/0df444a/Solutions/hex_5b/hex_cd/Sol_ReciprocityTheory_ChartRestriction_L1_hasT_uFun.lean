-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.hasT_uFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:20.327263+00:00
-- url     : https://prove2.me/submissions/93171afe-7cd9-4b32-9867-d77477a1587b

import Mathlib
import Definitions.hex_f2.hex_a1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedVeluFun
import Definitions.hex_5d.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedVeluAlg
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_69.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSeries
import Theorems.hex_ef.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_HasT_add
import Theorems.hex_79.hex_06.Thm_ReciprocityTheory_ChartRestriction_L1_hasT_const
import Theorems.hex_fe.hex_e5.Thm_ReciprocityTheory_ChartRestriction_L1_hasT_id
import Theorems.hex_b2.hex_dc.Thm_ReciprocityTheory_ChartRestriction_L1_HasT_pow
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_Th1_F_TaylorWp_T_pow
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_Th1_F_Universal_IsU_add
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_87.hex_2b.Thm_Formalism_L2_Th1_F_pOfLattice
import Theorems.hex_99.hex_4e.Thm_Formalism_L2_Th1_F_wpNumDen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (L : PeriodPair) : HasT (uFun L) (wpNum L.g₂ L.g₃) := by
  have h : HasT (L.weierstrassPExcept 0) (pOf L.g₂ L.g₃) :=
    ⟨L.analyticAt_weierstrassPExcept 0, pOfLattice L⟩
  rw [(wpNumDen ℂ L.g₂ L.g₃).1]
  have h3 := (hasT_const 1).add ((hasT_id.pow 2).mul h)
  rw [map_one] at h3
  exact h3
end ReciprocityTheory.ChartRestriction.L1
