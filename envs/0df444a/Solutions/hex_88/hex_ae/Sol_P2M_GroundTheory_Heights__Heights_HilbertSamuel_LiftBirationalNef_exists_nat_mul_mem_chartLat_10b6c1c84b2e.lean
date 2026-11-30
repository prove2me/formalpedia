-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:59.220067+00:00
-- url     : https://prove2.me/submissions/cc32cbc8-64ca-4f6b-9ef9-186cb8cfb625

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Theorems.hex_82.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
theorem _root_.solution {y : (Σ k, ι k) → Ω} {n : K → ℤ} {s : Ω} (hs : s ∈ KH.secOver ℚ y n) :
    ∃ m : ℕ, 0 < m ∧ (m : Ω) * s ∈ chartLat y n 1 := by
  classical
  have hc : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ m : ℕ, 0 < m ∧
      (m : Ω) * (s * ∏ k, y ⟨k, c k⟩ ^ (-n k)) ∈ chartRingZ y c := by
    intro c hc
    have h := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hs c) hc
    rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
    exact exists_mul_mem_adjoin_int h
  let m : (∀ k, ι k) → ℕ := fun c => if h : ∀ k, y ⟨k, c k⟩ ≠ 0 then (hc c h).choose else 1
  have hm : ∀ c, 0 < m c := fun c => by
    simp only [m]
    split_ifs with h
    · exact (hc c h).choose_spec.1
    · exact one_pos
  refine ⟨∏ c, m c, Finset.prod_pos fun c _ => hm c, ?_⟩
  intro c hc'
  obtain ⟨M, hM⟩ : m c ∣ ∏ c, m c := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
  have hmc : (m c : Ω) * (s * ∏ k, y ⟨k, c k⟩ ^ (-n k)) ∈ chartRingZ y c := by
    simp only [m, dif_pos hc']
    exact (hc c hc').choose_spec.2
  have he : ((∏ c, m c : ℕ) : Ω) * s * ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * n k)) =
      (M : Ω) * ((m c : Ω) * (s * ∏ k, y ⟨k, c k⟩ ^ (-n k))) := by
    simp only [hM, Nat.cast_mul, Nat.cast_one, one_mul]
    ring
  show ((∏ c, m c : ℕ) : Ω) * s * ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * n k)) ∈ chartRingZ y c
  rw [he]
  exact mul_mem (Subalgebra.natCast_mem _ _) hmc
end GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
