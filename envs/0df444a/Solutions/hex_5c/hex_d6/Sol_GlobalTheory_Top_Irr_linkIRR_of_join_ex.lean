-- Prove2me | solution 1 for GlobalTheory.Top.Irr.linkIRR_of_join_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:57:51.953294+00:00
-- url     : https://prove2.me/submissions/431b087a-4399-492e-a8fe-a14fabd6eb27

import Mathlib
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLabelWeightsOfGreenCuspidalParametrisa
import Definitions.hex_09.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkIRROfJoinEx
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_Top_Irr_tieAdmG_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_2c.hex_52.Thm_Formalism_L2_GlobalTheoryTheory_AllJoin_weight_of_join
import Theorems.hex_c1.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_rangeW_of_sizes
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_linkIRR_of_allRows
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Top GlobalTheory.Top.Irr
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.ConcNWeight Formalism.L2.GlobalTheoryTheory.AllJoin
namespace GlobalTheory.Top.Irr
theorem _root_.solution (eps Cs c : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) (hc : 0 < c) (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ A : AllRows (Fm.D x i),
      LabelCountGoodInjective A ∧ AllJoinA A ∧ admLq (Fm.D x i) ∧
        CountAllRows A (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) ∧ SizesRec (Fm.D x i) x Fm.ez Cs) :
    LinkIRR Fm := by
  obtain ⟨x0, hx0⟩ := h
  have hez : 0 < Fm.ez := div_pos he (lt_of_lt_of_le one_pos Fm.toFamCore.one_le_J)
  refine linkIRR_of_allRows eps Cs c he he1 hc Fm ⟨max x0 ((3 / 2 : ℝ) ^ (1 / Fm.ez)), fun x hx i => ?_⟩
  obtain ⟨A, hT, hJ, hL, hC, hS⟩ := hx0 x (le_trans (le_max_left _ _) hx) i
  have hx1 : (3 / 2 : ℝ) ^ (1 / Fm.ez) ≤ x := le_trans (le_max_right _ _) hx
  have hxe : 3 / 2 ≤ x ^ Fm.ez := by
    have hpos : 0 ≤ (3 / 2 : ℝ) ^ (1 / Fm.ez) := by positivity
    calc (3 / 2 : ℝ) = ((3 / 2 : ℝ) ^ (1 / Fm.ez)) ^ Fm.ez := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hez.ne', Real.rpow_one]
      _ ≤ x ^ Fm.ez := Real.rpow_le_rpow hpos hx1 hez.le
  exact ⟨A, hT, hC, weight_of_join hL (tieAdmG_holds _) (rangeW_of_sizes hS hxe) hJ, hS⟩
end GlobalTheory.Top.Irr
