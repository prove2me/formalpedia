-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_proof_3f3908ca59bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:26.405171+00:00
-- url     : https://prove2.me/submissions/439bed21-9835-4e93-a81d-089697181bee

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Theorems.hex_92.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9
import Theorems.hex_67.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_mul_4b5a37caea78
import Theorems.hex_f2.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_smul_one_3f403c3e2bb6
import Theorems.hex_a6.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_smul_one_e8b8231228ff
import Theorems.hex_e3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132
import Theorems.hex_13.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
import Theorems.hex_a1.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
import Theorems.hex_e5.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_isInvMat_of_mul_426fbdeb7429
import Theorems.hex_c8.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d
import Theorems.hex_61.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_mono_63435055d3d0
import Theorems.hex_0c.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_sec_ne_zero_a05d15cae692
import Theorems.hex_1f.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0
import Theorems.hex_f3.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_coordIdeal_const_mul_3829906984ce
import Theorems.hex_0c.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_linearIndependent_const_mul_430eedcdee0b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e4.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
theorem _root_.solution (hN : ChangeOfLatticeNested.Statement) : ChangeOfLattice.Statement := by
  intro D Ω _ _ κ _ I x B m m' hI hX hx hB hm hm'
  classical
  obtain ⟨C, hCB, hBC⟩ := exists_inv_of_isInvMat hB
  obtain ⟨c, hc0, hcC⟩ := exists_clear_den C
  obtain ⟨d, hd0, hdB⟩ := exists_clear_den B
  have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc0
  have hcΩ : (c : Ω) ≠ 0 := Nat.cast_ne_zero.2 hc0
  set S : Matrix (Ix κ) (Ix κ) ℚ := (c : ℚ) • 1 with hS
  set T : Matrix (Ix κ) (Ix κ) ℚ := (c : ℚ)⁻¹ • 1 with hT
  have hTS : T * S = 1 := by rw [hS, hT, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc, one_smul]
  have hST : S * T = 1 := by rw [hS, hT, smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hc, one_smul]
  have hSint : ∀ i j, ∃ k : ℤ, S i j = k := fun i j => by
    by_cases h : i = j
    · exact ⟨c, by simp [hS, h]⟩
    · exact ⟨0, by simp [hS, h]⟩
  have hSCint : ∀ i j, ∃ k : ℤ, (S * C) i j = k := fun i j => by
    simpa [hS, Matrix.smul_mul, Matrix.smul_apply] using hcC i j

  set x₀ := matAct S x with hx₀def
  have hx₀ : x₀ = fun i => (c : Ω) * x i := by
    rw [hx₀def, hS, matAct_smul_one]
    simp
  have hTz : ∀ z, z ≠ 0 → matActC T z ≠ 0 := fun z hz => by
    rw [hT, matActC_smul_one]
    exact smul_ne_zero (by simp [hc0]) hz
  set m₀ := pullMetric m T hTz
  have hm₀ : IsSmoothMetric m₀ := hm.comp (contDiff_matActC T).contDiffOn fun z hz => hTz z hz
  have hX₀ : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x₀) (D + 1) := by rwa [hx₀, coordIdeal_const_mul hcΩ]
  have hx₀li : LinearIndependent ℤ x₀ := by
    rw [hx₀]
    exact linearIndependent_const_mul hcΩ hx
  have eT : matAct T x₀ = x := by rw [hx₀def, matAct_mul, hTS, ChangeOfLatticeNested.matAct_one]
  have eBT : matAct (B * T) x₀ = matAct B x := by rw [hx₀def, matAct_mul, mul_assoc, hTS, mul_one]
  have sp1 : Submodule.span ℤ (Set.range x₀) ≤ Submodule.span ℤ (Set.range x) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => matAct_mem_span hSint x i)
  have sp2 : Submodule.span ℤ (Set.range x₀) ≤ Submodule.span ℤ (Set.range (matAct B x)) := by
    have e : x₀ = matAct (S * C) (matAct B x) := by rw [matAct_mul, mul_assoc, hCB, mul_one]
    rw [e]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => matAct_mem_span hSCint _ i)

  have h1 := hN D Ω κ I x₀ T m₀ m hI hX₀ hx₀li (isInvMat_of_mul hTS hST) hm₀ (fun z => rfl)
    (by rw [eT]; exact sp1)
  have h2 := hN D Ω κ I x₀ (B * T) m₀ m' hI hX₀ hx₀li
    (isInvMat_of_mul (A' := S * C) (by rw [mul_assoc, ← mul_assoc T, hTS, one_mul, hBC])
      (by rw [mul_assoc, ← mul_assoc C, hCB, one_mul, hST]))
    hm₀ (fun z => (by rw [← matActC_mul, hm'] : m'.ρ (matActC (B * T) z) = m.ρ (matActC T z)))
    (by rw [eBT]; exact sp2)
  rw [eT] at h1
  rw [eBT] at h2

  have hcoc : ∀ n : ℕ,
      latLogIndex x (matAct B x) n = latLogIndex x₀ (matAct B x) n - latLogIndex x₀ x n := by
    intro n
    have hM1 := sec_mono sp1 n
    have hM2 := sec_mono sp2 n
    have f1 : (sec ℤ x₀ n).toAddSubgroup.relIndex (sec ℤ x n).toAddSubgroup ≠ 0 := by
      refine relIndex_sec_ne_zero (N := c) (by exact_mod_cast hc0) (fun i => ?_) n
      have e : (c : ℤ) • x i = x₀ i := by
        rw [hx₀, zsmul_eq_mul]
        push_cast
        rfl
      rw [e]
      exact Submodule.subset_span ⟨i, rfl⟩
    have f2 : (sec ℤ x₀ n).toAddSubgroup.relIndex (sec ℤ (matAct B x) n).toAddSubgroup ≠ 0 := by
      refine relIndex_sec_ne_zero (N := c * d) (mul_ne_zero (by exact_mod_cast hc0) (by exact_mod_cast hd0)) (fun i => ?_) n
      have e : ((c : ℤ) * d) • matAct B x i = matAct ((d : ℚ) • B) x₀ i := by
        rw [hx₀, zsmul_eq_mul]
        simp only [matAct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact matAct_mem_span (fun i j => by simpa [Matrix.smul_apply] using hdB i j) x₀ i
    have one1 : (sec ℤ x n).toAddSubgroup.relIndex (sec ℤ x₀ n).toAddSubgroup = 1 :=
      AddSubgroup.relIndex_eq_one.2 fun _ h => hM1 h
    have one2 : (sec ℤ (matAct B x) n).toAddSubgroup.relIndex (sec ℤ x₀ n).toAddSubgroup = 1 :=
      AddSubgroup.relIndex_eq_one.2 fun _ h => hM2 h
    unfold latLogIndex
    rw [log_relIndex_cocycle (fun _ h => hM1 h) (fun _ h => hM2 h) f1 f2, one1, one2]
    simp
  refine (h2.sub h1).congr_left fun n => ?_
  rw [hcoc n]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
