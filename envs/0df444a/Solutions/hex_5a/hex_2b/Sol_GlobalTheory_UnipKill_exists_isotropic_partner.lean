-- Prove2me | solution 1 for GlobalTheory.UnipKill.exists_isotropic_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:49:00.974788+00:00
-- url     : https://prove2.me/submissions/4211b3dc-8d5c-46bc-8278-077e9054e385

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIsIntegralIwasawaDecompositionStatement
import Definitions.hex_28.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsotropicDualLatticeVector
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ad.hex_e9.Thm_GlobalTheory_FlagData_cc_herm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_f0.hex_ad.Thm_GlobalTheory_HermModel_herm_sub_left
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_SelfCube_herm_smul_left
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_UnRep_ReflStep_herm_smul_left
import Theorems.hex_48.hex_68.Thm_GlobalTheory_UnipKill_cc_cc
import Theorems.hex_43.hex_1f.Thm_GlobalTheory_UnipKill_cc_herm
import Theorems.hex_fe.hex_25.Thm_GlobalTheory_UnipKill_cc_inv
import Theorems.hex_aa.hex_85.Thm_GlobalTheory_UnipKill_cc_mul
import Theorems.hex_80.hex_8b.Thm_GlobalTheory_UnipKill_cc_natCast
import Theorems.hex_20.hex_9d.Thm_GlobalTheory_UnipKill_cc_one
import Theorems.hex_e8.hex_ea.Thm_GlobalTheory_UnipKill_cc_two
import Theorems.hex_00.hex_33.Thm_GlobalTheory_UnipKill_eq_zero_of_herm
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_UnipKill_herm_smul_left
import Theorems.hex_26.hex_30.Thm_GlobalTheory_UnipKill_herm_smul_right
import Theorems.hex_a1.hex_fd.Thm_GlobalTheory_UnipKill_herm_sub_left
import Theorems.hex_3f.hex_e6.Thm_GlobalTheory_UnipKill_herm_sub_right
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_88.Thm_P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_25.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_herm
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_6d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_left
import Theorems.hex_65.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_right
import Theorems.hex_ce.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_cc_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
namespace GlobalTheory.UnipKill
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (X : Data E N) (ξ : Fin N → E) (hξΛ : ξ ∈ X.Λ) (hξ : ξ ≠ 0) (hξξ : herm X.Gm ξ ξ = 0) :
    ∃ (η : Fin N → E) (d : ℕ), 0 < d ∧ η ∈ X.Λ ∧ herm X.Gm ξ η = d ∧ herm X.Gm η η = 0 := by
  have hG := X.Gm_herm
  obtain ⟨y, hy⟩ : ∃ y, herm X.Gm ξ y ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hξ (eq_zero_of_herm X.Gm X.Gm_det ξ hno)
  have h1 : herm X.Gm ξ ((cc (herm X.Gm ξ y))⁻¹ • y) = 1 := by
    rw [herm_smul_right, cc_inv, cc_cc]; exact inv_mul_cancel₀ hy
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = (cc (herm X.Gm ξ y))⁻¹ • y := ⟨_, rfl⟩
  rw [← hy1] at h1
  have h1' : herm X.Gm y1 ξ = 1 := by
    rw [← cc_herm X.Gm hG, h1, cc_one]
  have hhc : cc (herm X.Gm y1 y1) = herm X.Gm y1 y1 := cc_herm X.Gm hG y1 y1
  have hhalf : cc (herm X.Gm y1 y1 / 2) = herm X.Gm y1 y1 / 2 := by
    rw [div_eq_mul_inv, cc_mul, cc_inv, cc_two, hhc]
  have e1 : herm X.Gm ξ (y1 - (herm X.Gm y1 y1 / 2) • ξ) = 1 := by
    rw [herm_sub_right, herm_smul_right, h1, hξξ]; ring
  have e2 : herm X.Gm (y1 - (herm X.Gm y1 y1 / 2) • ξ) (y1 - (herm X.Gm y1 y1 / 2) • ξ) = 0 := by
    rw [herm_sub_left, herm_sub_right, herm_sub_right, herm_smul_right, herm_smul_right,
      herm_smul_left, herm_smul_left, h1, h1', hξξ, hhalf]
    ring
  obtain ⟨d, hd, hdΛ⟩ := GlobalTheory.T.exists_nat_smul_mem_lattice' E N X (y1 - (herm X.Gm y1 y1 / 2) • ξ)
  refine ⟨(d : E) • (y1 - (herm X.Gm y1 y1 / 2) • ξ), d, hd, hdΛ, ?_, ?_⟩
  · rw [herm_smul_right, cc_natCast, e1, mul_one]
  · rw [herm_smul_left, herm_smul_right, e2]; ring
end GlobalTheory.UnipKill
