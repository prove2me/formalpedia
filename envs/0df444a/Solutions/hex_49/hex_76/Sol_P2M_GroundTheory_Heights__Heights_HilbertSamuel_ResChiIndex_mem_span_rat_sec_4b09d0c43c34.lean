-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:36:00.569724+00:00
-- url     : https://prove2.me/submissions/c2cb6044-726b-475d-9d26-8b66289dbc8e

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a1.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
import Theorems.hex_13.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
import Theorems.hex_50.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3
import Theorems.hex_4e.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_smul_pow_mem_d913eb47edfc
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
theorem _root_.solution (A : Matrix J J ℚ) (x : J → Ω) (n : ℕ) :
    ∀ s ∈ sec ℤ (matAct A x) n, s ∈ Submodule.span ℚ (sec ℤ x n : Set Ω) := by
  intro s hs
  obtain ⟨c, hc0, hc⟩ := ChangeOfLattice.exists_clear_den A
  have hi : ∀ i, (c : ℤ) • matAct A x i ∈ Submodule.span ℤ (Set.range x) := by
    intro i
    have e : (c : ℤ) • matAct A x i = matAct ((c : ℚ) • A) x i := by
      simp [matAct, Finset.mul_sum, zsmul_eq_mul, mul_assoc]
    rw [e]
    refine ChangeOfLattice.matAct_mem_span (fun i j => ?_) x i
    obtain ⟨k, hk⟩ := hc i j
    exact ⟨k, by rw [Matrix.smul_apply, smul_eq_mul, hk]⟩
  have hy : ∀ l ∈ Submodule.span ℤ (Set.range (matAct A x)), (c : ℤ) • l ∈ Submodule.span ℤ (Set.range x) := by
    intro l hl
    have hle : Submodule.span ℤ (Set.range (matAct A x)) ≤
        (Submodule.span ℤ (Set.range x)).comap ((c : ℤ) • LinearMap.id) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using hi i)
    simpa using hle hl
  rw [ChangeOfLattice.sec_eq_pow] at hs
  have hcs := ChangeOfLattice.smul_pow_mem hy n s hs
  rw [← ChangeOfLattice.sec_eq_pow] at hcs
  have hc' : ((c : ℚ) ^ n : Ω) ≠ 0 := by exact_mod_cast pow_ne_zero n hc0
  have e2 : s = (((c : ℚ) ^ n)⁻¹ : ℚ) • ((c : ℤ) ^ n • s) := by
    rw [Rat.smul_def, zsmul_eq_mul]
    push_cast
    field_simp
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hcs)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
