-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBigRefined_proof_50f6899a643b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:58.165138+00:00
-- url     : https://prove2.me/submissions/bc8afef1-2969-4899-83d9-6e8f456dd8cf

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountMonoLattice
import Theorems.hex_31.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73
import Theorems.hex_8f.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithmeticVolumeBigRefined
theorem _root_.solution (hG6p : ArithmeticVolumeBig.Statement) (hPk : PackingStatement) :
    ArithmeticVolumeBigRefined.Statement := by
  intro K _ ι _ Ω _ y D A P0 II hD hII har hb hP0 hs hnef hc
  refine (hG6p K ι Ω y D A P0 II hD hII har hb hP0 hs hnef hc).trans ?_
  obtain ⟨hfin, C, hC⟩ := hPk K ι Ω y D A (chartLatNm y A.a) har hb hs.1 (fun _ => le_rfl)
  unfold arVolP
  simp only [one_mul]
  have hden : ∀ k : ℕ, 0 ≤ ((k : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := fun k => by positivity
  refine limsup_le_limsup (Eventually.of_forall fun k => div_le_div_of_nonneg_right
      (smallSectionCount_mono_lattice _ k (chartLat_le_chartLatNm y A.a k) (hfin k)) (hden k)) ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop (fun k => div_nonneg (Real.log_natCast_nonneg _) (hden k))
  · refine isBoundedUnder_of_eventually_le (a := |C| * 2 ^ (D + 1) * ((D + 1).factorial : ℝ))
      (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hF : (0 : ℝ) < (D + 1).factorial := by positivity
    have hkp : (0 : ℝ) < (k : ℝ) ^ (D + 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h2 : C * ((k : ℝ) + 1) ^ (D + 1) ≤ |C| * (2 * (k : ℝ)) ^ (D + 1) :=
      calc C * ((k : ℝ) + 1) ^ (D + 1) ≤ |C| * ((k : ℝ) + 1) ^ (D + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (2 * (k : ℝ)) ^ (D + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (abs_nonneg C)
    calc smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) k
        ≤ |C| * (2 * (k : ℝ)) ^ (D + 1) := (hC k).trans h2
      _ = |C| * 2 ^ (D + 1) * ((D + 1).factorial : ℝ) * ((k : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
          rw [mul_pow]; field_simp
end ArithmeticVolumeBigRefined
end GroundTheory.Heights₂.Heights.HilbertSamuel
