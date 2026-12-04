-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.kerPoly_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:09:13.163248+00:00
-- url     : https://prove2.me/submissions/4654038d-ddda-484d-a8bb-4e9f5288e146

import Mathlib
import Definitions.hex_69.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSeries
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj
import Definitions.hex_6b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSqrt
import Definitions.hex_fe.hex_ec.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerPoly
import Theorems.hex_94.hex_68.Thm_ReciprocityTheory_ChartRestriction_L1_wpNum_coeff_mem
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_Th1_F_TaylorWp_T_pow
import Theorems.hex_b2.hex_dc.Thm_ReciprocityTheory_ChartRestriction_L1_HasT_pow
import Theorems.hex_2a.hex_8c.Thm_ReciprocityTheory_ChartRestriction_L1_IsHalfReps_fW_ne
import Theorems.hex_a6.hex_f8.Thm_ReciprocityTheory_ChartRestriction_L1_proj_trick
import Theorems.hex_88.hex_95.Thm_ReciprocityTheory_ChartRestriction_L1_rootPoly_monic
import Theorems.hex_30.hex_fe.Thm_ReciprocityTheory_ChartRestriction_L1_rootPoly_natDegree
import Theorems.hex_b4.hex_d2.Thm_ReciprocityTheory_ChartRestriction_L1_sqrt_poly
import Theorems.hex_02.hex_19.Thm_ReciprocityTheory_ChartRestriction_L1_veluNum_coprime
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_L1_veluNum_natDegree_le
import Theorems.hex_70.hex_05.Thm_ReciprocityTheory_ChartRestriction_L1_velu_series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (L : PeriodPair) (α : ℂ) (T : Finset ℂ) (hα : α ≠ 0) (hs : MulStable L α)
    (hT : IsHalfReps L α T) (k : Subfield ℂ) (h2 : L.g₂ ∈ k) (h3 : L.g₃ ∈ k) (hk : α ∈ k) :
    ∀ i, (rootPoly (xsOf L T)).coeff i ∈ k := by
  apply sqrt_poly k _ (rootPoly_monic _)
  refine proj_trick k (wpNum L.g₂ L.g₃) (PowerSeries.rescale α (wpNum L.g₂ L.g₃))
    (wpNum_coeff_mem k h2 h3) ?_ ?_ (veluNum L.g₂ L.g₃ (xsOf L T)) (rootPoly (xsOf L T) ^ 2)
    (2 * (xsOf L T).card) (veluNum_natDegree_le _ _ _) ((rootPoly_monic _).pow 2) ?_
    (veluNum_coprime _ _ _ fun x hx => hT.fW_ne hx) (velu_series L α T hα hs hT)
  · intro n
    rw [PowerSeries.coeff_rescale]
    exact k.mul_mem (k.pow_mem hk n) (wpNum_coeff_mem k h2 h3 n)
  · simp [wpNum]
  · rw [(rootPoly_monic _).natDegree_pow, rootPoly_natDegree]
end ReciprocityTheory.ChartRestriction.L1
