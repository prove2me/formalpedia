-- Prove2me | solution 1 for PI.WGL.LTB.top_component_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:37:58.455508+00:00
-- url     : https://prove2.me/submissions/b49b720a-a4e0-4520-983e-4a6f1720d922

import Definitions.hex_e1.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleM
import Definitions.hex_a9.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleB
import Theorems.hex_e9.hex_4e.Thm_PI_WGL_LTB_initMinor_perm
import Theorems.hex_0f.hex_ca.Thm_PI_WGL_LTB_initMinor_not_inj
import Theorems.hex_95.hex_2f.Thm_PI_WGL_LTB_unl_perm
import Theorems.hex_f2.hex_10.Thm_PI_WGL_LTB_lif_perm
import Theorems.hex_2b.hex_26.Thm_PI_WGL_LTB_unl_not_inj
import Theorems.hex_f8.hex_14.Thm_PI_WGL_LTB_lif_not_inj
import Theorems.hex_ca.hex_97.Thm_PI_WGL_LTB_top_entries
import Theorems.hex_50.hex_b5.Thm_PI_WGL_LTB_top_perm
import Theorems.hex_61.hex_3e.Thm_PI_WGL_LTB_tupCnt_std
import Theorems.hex_c1.hex_f2.Thm_PI_WGL_LTB_bidet_std
import Theorems.hex_d6.hex_4f.Thm_P2M_PI_WGL_LTB_prod_zsmul__592017267ea1
import Theorems.hex_3a.hex_14.Thm_PI_WGL_LTB_mlift_std
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WGL PI.WGL.LTB
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial PI.WGL.LTM
namespace PI.WGL.LTB
theorem _root_.solution : TopPart := by
  intro n N h lam sg hI K sz hsz hsh L hL
  have hext : bideterminant ℤ sz hsz (stdT sz hsz) = extremal ℤ n sg := by
    rw [bidet_std sz hsz _ hsh]
    unfold extremal
    rfl
  refine ⟨?_, (tupCnt_std sz hsz).trans hsh, hext, mlift_std h lam sg hI sz hsz hsh L hL⟩
  intro J hJ
  by_cases hinj : ∀ k, Function.Injective (J k)
  · have hlt := top_entries sz hsz J hinj (hJ.trans hsh.symm)
    choose σ hσ using top_perm sz hsz J hinj hlt
    refine ⟨∏ k, (Equiv.Perm.sign (σ k) : ℤ), ?_, ?_⟩
    · have e1 : bideterminant ℤ sz hsz J = (∏ k, (Equiv.Perm.sign (σ k) : ℤ)) • bideterminant ℤ sz hsz (stdT sz hsz) := by
        unfold bideterminant
        rw [← prod_zsmul']
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [hσ k, initMinor_perm]
      rw [e1, hext]
    · have e2 : Mlift h lam sg sz hsz L J =
          (∏ k, (Equiv.Perm.sign (σ k) : ℤ)) • Mlift h lam sg sz hsz L (stdT sz hsz) := by
        unfold Mlift
        rw [← mul_smul_comm, ← prod_zsmul']
        congr 1
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [hσ k]
        split_ifs
        · exact lif_perm h _ _ _
        · exact unl_perm h _ _ _
      rw [e2, mlift_std h lam sg hI sz hsz hsh L hL]
  · obtain ⟨k0, hk0⟩ := not_forall.mp hinj
    refine ⟨0, ?_, ?_⟩
    · rw [zero_smul]
      unfold bideterminant
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (initMinor_not_inj _ _ hk0)
    · rw [zero_smul]
      unfold Mlift
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ k0)
      try dsimp only
      split_ifs
      · exact lif_not_inj h _ _ hk0
      · exact unl_not_inj h _ _ hk0
end PI.WGL.LTB
