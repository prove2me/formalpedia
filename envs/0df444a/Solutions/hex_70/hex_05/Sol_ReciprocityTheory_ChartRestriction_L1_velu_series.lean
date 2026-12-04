-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.velu_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:08:54.53251+00:00
-- url     : https://prove2.me/submissions/f3197158-6420-44d0-9f3e-281dba05754e

import Mathlib
import Definitions.hex_f2.hex_a1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedVeluFun
import Definitions.hex_5d.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedVeluAlg
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_69.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSeries
import Theorems.hex_5b.hex_cd.Thm_ReciprocityTheory_ChartRestriction_L1_hasT_uFun
import Theorems.hex_55.hex_a5.Thm_ReciprocityTheory_ChartRestriction_L1_uFun_eq
import Theorems.hex_91.hex_5c.Thm_ReciprocityTheory_ChartRestriction_L1_hasT_homF
import Theorems.hex_1a.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_homF_eq
import Theorems.hex_b8.hex_34.Thm_ReciprocityTheory_ChartRestriction_L1_eventually_notMem
import Theorems.hex_ed.hex_f7.Thm_ReciprocityTheory_ChartRestriction_L1_xs_notMem
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_94.hex_79.Thm_Formalism_L2_Th1_F_IsogenyPAux_eventually_notMem
import Theorems.hex_95.hex_3a.Thm_Formalism_L2_Th1_F_OnePole_eventually_notMem
import Theorems.hex_7a.hex_83.Thm_Formalism_L2_Th1_F_PDeriv_eventually_notMem
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_8c.hex_4d.Thm_Formalism_L2_Th1_F_ThreeTermRelation_eventually_notMem
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_27.hex_79.Thm_Formalism_L2_Th1_F_taylorRing
import Theorems.hex_88.hex_95.Thm_ReciprocityTheory_ChartRestriction_L1_rootPoly_monic
import Theorems.hex_30.hex_fe.Thm_ReciprocityTheory_ChartRestriction_L1_rootPoly_natDegree
import Theorems.hex_f6.hex_51.Thm_ReciprocityTheory_ChartRestriction_L1_veluNum_eval
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_L1_veluNum_natDegree_le
import Theorems.hex_5e.hex_9d.Thm_ReciprocityTheory_ChartRestriction_L1_velu_fun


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
theorem _root_.solution (L : PeriodPair) (α : ℂ) (T : Finset ℂ) (hα : α ≠ 0) (hs : MulStable L α)
    (hT : IsHalfReps L α T) :
    PowerSeries.rescale α (wpNum L.g₂ L.g₃)
        * homS (wpNum L.g₂ L.g₃) (2 * (xsOf L T).card) (rootPoly (xsOf L T) ^ 2)
      = homS (wpNum L.g₂ L.g₃) (2 * (xsOf L T).card + 1) (veluNum L.g₂ L.g₃ (xsOf L T)) := by
  have hu := hasT_uFun L
  have h1 := (hu.rescale α).mul (hasT_homF hu (2 * (xsOf L T).card) (rootPoly (xsOf L T) ^ 2))
  have h2 := hasT_homF hu (2 * (xsOf L T).card + 1) (veluNum L.g₂ L.g₃ (xsOf L T))
  rw [← h1.2, ← h2.2]
  refine taylorRing.2.2.2 _ _ ((h1.1.frequently_eq_iff_eventually_eq h2.1).1 ?_)
  refine Filter.Eventually.frequently ?_
  filter_upwards [eventually_notMem L hα] with z hz
  obtain ⟨hz0, hzα⟩ := hz
  have hx := xs_notMem L hs hT hzα
  have hd : (rootPoly (xsOf L T) ^ 2).natDegree ≤ 2 * (xsOf L T).card := by
    rw [(rootPoly_monic (xsOf L T)).natDegree_pow, rootPoly_natDegree]
  rw [homF_eq hd (uFun_eq L hz0), homF_eq (veluNum_natDegree_le _ _ _) (uFun_eq L hz0),
    uFun_eq L (mul_ne_zero hα hz0), veluNum_eval _ _ _ hx, ← velu_fun L α T hα hs hT z hzα,
    Polynomial.eval_pow]
  ring
end ReciprocityTheory.ChartRestriction.L1
