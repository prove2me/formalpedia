-- Prove2me | solution 1 for GlobalTheory.T.exists_totalExponent_topWeight_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:40:05.21773+00:00
-- url     : https://prove2.me/submissions/d7613de5-a450-4f12-b228-ba59ea2fd186

import Mathlib
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLatticeExactExponentBlockCut
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_38.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotalExponentTopWeightBound
import Theorems.hex_a0.hex_36.Thm_Formalism_CohomologicalDescent_E_exIntervalLt_of_exCut
import Theorems.hex_32.hex_78.Thm_Formalism_CohomologicalDescent_LA_exact_z_specialization
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_2d.hex_a6.Thm_GlobalTheory_LeviCut_GridProof_comm_off
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
import Theorems.hex_67.hex_cf.Thm_GlobalTheory_LeviCut_GridProof_commute_proj_proj
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_LeviCut_GridProof_fill
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_LeviCut_GridProof_grid_succ
import Theorems.hex_35.hex_5f.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid_pair
import Theorems.hex_c8.hex_32.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_row
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_twist
import Theorems.hex_c7.hex_db.Thm_GlobalTheory_LeviCut_GridProof_keeps_rootP_far
import Theorems.hex_84.hex_53.Thm_GlobalTheory_LeviCut_GridProof_keeps_rows_pair
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm
import Theorems.hex_20.hex_08.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_X_pow
import Theorems.hex_b7.hex_a0.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_Y_pow
import Theorems.hex_cb.hex_66.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_X_Y_pow
import Theorems.hex_b1.hex_84.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_coef_succ
import Theorems.hex_17.hex_d2.Thm_GlobalTheory_LeviCut_StepScalarProof_E_pow
import Theorems.hex_c3.hex_c2.Thm_GlobalTheory_LeviCut_StepScalarProof_partial_sum
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_LeviCut_StepScalarProof_phi_adjF_pow
import Theorems.hex_7f.hex_03.Thm_GlobalTheory_LeviCut_cut_incl
import Theorems.hex_d1.hex_7b.Thm_GlobalTheory_LeviCut_hw_first
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LeviCut_lpHw_pos
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_a3.hex_91.Thm_GlobalTheory_LeviCut_lp_comm
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_LeviCut_lp_hw
import Theorems.hex_39.hex_93.Thm_GlobalTheory_LeviCut_lp_ten_int
import Theorems.hex_7d.hex_be.Thm_GlobalTheory_LeviCut_lp_vanish
import Theorems.hex_64.hex_08.Thm_GlobalTheory_LeviCut_nuNext_natAdd
import Theorems.hex_94.hex_81.Thm_GlobalTheory_LeviCut_prod_tmul_prod
import Theorems.hex_1b.hex_56.Thm_GlobalTheory_LeviCut_resT_lpMinor_le
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_SignedHC_descEnum_mem
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_SignedHC_highestWeight_int
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla
import Theorems.hex_23.hex_5c.Thm_GlobalTheory_T_adjoint_action_endomorphism_weight_bound
import Theorems.hex_3d.hex_a8.Thm_GlobalTheory_T_beta_integral_denominator_bound
import Theorems.hex_4d.hex_ba.Thm_GlobalTheory_T_dualWeylLattice_subst_increasing_map_stable
import Theorems.hex_04.hex_b4.Thm_GlobalTheory_T_dualWeylModuleStructureGl_proof
import Theorems.hex_67.hex_1b.Thm_GlobalTheory_T_dualWeylRestrictionLatticeTensor_of_substitutionStable
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_T_dualWeylWeightSpreadBound_proof
import Theorems.hex_b3.hex_6a.Thm_GlobalTheory_T_dualWeyl_restriction_rowOperators
import Theorems.hex_23.hex_6a.Thm_GlobalTheory_T_dualWeyl_schur_endomorphism
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_T_projectorGridScalar_of_projectorScalar
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_T_projector_grid_denominator_bound
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_T_rank_two_consecutive_projector_invariance
import Theorems.hex_23.hex_ec.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
import Theorems.hex_36.hex_72.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
import Theorems.hex_d0.hex_9c.Thm_P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188
import Theorems.hex_6c.hex_05.Thm_P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
section Comb
variable {G : GlobalTheory.SignedHC.GridData}
end Comb
end GlobalTheory.ChiGrid
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
namespace GridData
variable (G : GridData)
end GridData
end GlobalTheory.SignedHC
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset GlobalTheory.SignedHC
private theorem entries_top_bound (D : D7) (large₂ : SizeData₂ D) (hS : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂) (τ : D.what₂.Tau)
    (C : ℝ) (hC : C = 1) :
    ∀ x ∈ GlobalTheory.SignedHC.entries (Node.par D C (.top D.R.m) τ),
      -(6 * large₂.sc.b) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * large₂.sc.b := by
  subst hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSc, hbe, -⟩ := hS
  have hk := D.R.m_add_three_le_k
  have hm2 := D.R.two_le_m
  have hga : 2 * bigN D ^ 3 + 2 * sLen D + 3 ≤ gap D 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN3 : bigN D ≤ bigN D ^ 3 := Nat.le_self_pow (by norm_num) _
  have htN : D.R.t ≤ bigN D := by
    unfold bigN
    have h1 : D.R.t ≤ D.R.m * (D.R.t + sLen D + 1) :=
      le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ (by omega))
    exact le_trans h1 (Nat.le_add_left _ _)
  have hScpos := large₂.Sc_pos
  have htga : (D.R.t : ℝ) + 3 ≤ (gap D 1 : ℝ) := by exact_mod_cast (by omega : D.R.t + 3 ≤ gap D 1)
  have hm1 : (3 : ℝ) ≤ (D.R.m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hm2
    linarith
  have hga0 : (0 : ℝ) ≤ (gap D 1 : ℝ) := Nat.cast_nonneg _
  have hmγ : (gap D 1 : ℝ) ≤ ((D.R.m : ℝ) + 1) * (gap D 1 : ℝ) := by nlinarith
  have htb : (D.R.t : ℝ) ≤ large₂.sc.b := by linarith
  have hb1 : 3 ≤ large₂.sc.b := by linarith
  set G := num D 1 τ with hG
  have hGm : G.m = D.R.m := rfl
  have hGga : G.ga = gap D 1 := rfl
  have hGt : G.t = D.R.t := rfl
  have hSc' : large₂.Sc + ((G.m : ℝ) + 1) * (G.ga : ℝ) + 1 / 2 ≤ large₂.sc.b := hSc
  have hmγ' : (0 : ℝ) ≤ ((G.m : ℝ) + 1) * (G.ga : ℝ) := by positivity
  have hv : ∀ i, 2 ≤ i → i ≤ D.R.k → (-1 : ℝ) ≤ ((G.v i : ℤ) : ℝ) ∧ ((G.v i : ℤ) : ℝ) ≤ large₂.Sc := by
    intro i h1 h2
    have hi : i - 2 < D.R.k - 1 := by omega
    have hc := large₂.cloud_v τ ⟨i - 2, hi⟩
    have e : G.v i = ⌊(D.hc τ).v ⟨i - 2, hi⟩⌋ := by
      show GlobalTheory.SignedHC.GridData.extend 2 (D.hc τ).v i = _
      unfold GlobalTheory.SignedHC.GridData.extend
      rw [dif_pos hi]
    rw [e]
    have f1 : ((⌊(D.hc τ).v ⟨i - 2, hi⟩⌋ : ℤ) : ℚ) ≤ (D.hc τ).v ⟨i - 2, hi⟩ := Int.floor_le _
    have f2 : (D.hc τ).v ⟨i - 2, hi⟩ < ((⌊(D.hc τ).v ⟨i - 2, hi⟩⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
    have g1 : ((⌊(D.hc τ).v ⟨i - 2, hi⟩⌋ : ℤ) : ℝ) ≤ (((D.hc τ).v ⟨i - 2, hi⟩ : ℚ) : ℝ) := by exact_mod_cast f1
    have g2 : (((D.hc τ).v ⟨i - 2, hi⟩ : ℚ) : ℝ) < ((⌊(D.hc τ).v ⟨i - 2, hi⟩⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast f2
    constructor <;> linarith [hc.1, hc.2]
  have he : ∀ l, 1 ≤ l → l ≤ D.R.m → (-1 : ℝ) ≤ ((G.e l : ℤ) : ℝ) ∧ ((G.e l : ℤ) : ℝ) ≤ 4 * large₂.sc.b := by
    intro l h1 h2
    have hl : l - 1 < D.R.m := by omega
    have hc := hbe τ ⟨l - 1, hl⟩
    have hgap := (D.hc τ).gap_be ⟨l - 1, hl⟩
    have e : G.e l = ⌊(D.hc τ).e ⟨l - 1, hl⟩⌋ := by
      show GlobalTheory.SignedHC.GridData.extend 1 (D.hc τ).e l = _
      unfold GlobalTheory.SignedHC.GridData.extend
      rw [dif_pos hl]
    rw [e]
    have hpos : (0 : ℚ) < (D.hc τ).e ⟨l - 1, hl⟩ := by
      have h0 : (0 : ℚ) < (D.hc τ).b ⟨l - 1, hl⟩ := by exact_mod_cast hc.1
      have h3 : (0 : ℚ) ≤ (D.R.t : ℚ) := Nat.cast_nonneg _
      linarith
    have f1 : ((⌊(D.hc τ).e ⟨l - 1, hl⟩⌋ : ℤ) : ℚ) ≤ (D.hc τ).e ⟨l - 1, hl⟩ := Int.floor_le _
    have f2 : (D.hc τ).e ⟨l - 1, hl⟩ < ((⌊(D.hc τ).e ⟨l - 1, hl⟩⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
    have g1 : ((⌊(D.hc τ).e ⟨l - 1, hl⟩⌋ : ℤ) : ℝ) ≤ (((D.hc τ).e ⟨l - 1, hl⟩ : ℚ) : ℝ) := by exact_mod_cast f1
    have g2 : (((D.hc τ).e ⟨l - 1, hl⟩ : ℚ) : ℝ) < ((⌊(D.hc τ).e ⟨l - 1, hl⟩⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast f2
    have g3 : (0 : ℝ) < (((D.hc τ).e ⟨l - 1, hl⟩ : ℚ) : ℝ) := by exact_mod_cast hpos
    have g4 : (((D.hc τ).e ⟨l - 1, hl⟩ : ℚ) : ℝ) ≤ 4 * large₂.sc.b := hc.2
    constructor <;> linarith
  have hv2 := hv 2 le_rfl (by omega)
  intro x hx
  have hx' : x ∈ G.weightX D.R.m := by
    rw [show Node.par D 1 (.top D.R.m) τ = GlobalTheory.SignedHC.plus (G.weightX D.R.m) from rfl,
      GlobalTheory.SignedHC.entries_plus] at hx
    exact hx
  rcases GlobalTheory.SignedHC.GridData.mem_weightX.1 hx' with h | h | ⟨i, h1, h2, h⟩ | ⟨l, h1, h2, h⟩
  · obtain ⟨i, hi, rfl⟩ := GlobalTheory.SignedHC.GridData.mem_tops.1 h
    have hiR : (i : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have p1 : 0 ≤ ((G.m : ℝ) + 1 - i) * (G.ga : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have p2 : ((G.m : ℝ) + 1 - i) * (G.ga : ℝ) ≤ ((G.m : ℝ) + 1) * (G.ga : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    simp only [GlobalTheory.SignedHC.GridData.a]
    push_cast
    constructor <;> linarith
  · obtain ⟨i, h1, h2, rfl⟩ := GlobalTheory.SignedHC.GridData.mem_cloudHalf.1 h
    have hvi := hv i h1 h2
    simp only [GlobalTheory.SignedHC.GridData.vHalf]
    push_cast
    constructor <;> linarith
  · have hb := GlobalTheory.ChiGrid.blockC'_between (num_nearMid D 1 τ) (odd_sLen D).pos (sLen_lt_gap D 1) h1 h2 h
    have c1 : ((G.a i : ℚ) : ℝ) < (x : ℝ) := by exact_mod_cast hb.1
    have c2 : (x : ℝ) < ((G.a i + G.ga : ℚ) : ℝ) := by exact_mod_cast hb.2
    simp only [GlobalTheory.SignedHC.GridData.a] at c1 c2
    push_cast at c1 c2
    have hiR : (i : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast h2
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
    have p1 : 0 ≤ ((G.m : ℝ) + 1 - i) * (G.ga : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have p2 : ((G.m : ℝ) + 1 - i) * (G.ga : ℝ) + (G.ga : ℝ) ≤ ((G.m : ℝ) + 1) * (G.ga : ℝ) := by
      have : ((G.m : ℝ) + 1 - i) * (G.ga : ℝ) + (G.ga : ℝ) = ((G.m : ℝ) + 1) * (G.ga : ℝ) - (i - 1) * (G.ga : ℝ) := by
        ring
      rw [this]
      have : 0 ≤ ((i : ℝ) - 1) * (G.ga : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    constructor <;> linarith
  · have hab := abs_le.1 (GlobalTheory.SignedHC.abs_sub_le_of_mem_block h)
    have hel := he l h1 h2
    have c1 : (x : ℝ) ≤ -((G.e l : ℤ) : ℝ) + (G.t : ℝ) / 2 := by
      have h' : x ≤ -((G.e l : ℤ) : ℚ) + (G.t : ℚ) / 2 := by push_cast at hab; linarith [hab.2]
      have h'' : (x : ℝ) ≤ ((-((G.e l : ℤ) : ℚ) + (G.t : ℚ) / 2 : ℚ) : ℝ) := Rat.cast_le.2 h'
      push_cast at h''
      linarith
    have c2 : -((G.e l : ℤ) : ℝ) - (G.t : ℝ) / 2 ≤ (x : ℝ) := by
      have h' : -((G.e l : ℤ) : ℚ) - (G.t : ℚ) / 2 ≤ x := by push_cast at hab; linarith [hab.1]
      have h'' : ((-((G.e l : ℤ) : ℚ) - (G.t : ℚ) / 2 : ℚ) : ℝ) ≤ (x : ℝ) := Rat.cast_le.2 h'
      push_cast at h''
      linarith
    have htb' : (G.t : ℝ) ≤ large₂.sc.b := htb
    have ht0 : (0 : ℝ) ≤ (G.t : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
end GlobalTheory.FinSize
end
end
section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
noncomputable section
namespace GlobalTheory.LeviCut
theorem ExCut₂ (hG : GridInv) (hA : AdjBdd) (hS : GridScalar) (hI : GridInt) (hN : NablaGl) (hB : NablaBdd)
    (hSch : NablaSchur) (hL : LeviProj) (hD : BetaDen) : Formalism.CohomologicalDescent.E.ExCut := by
  intro N lam hlam l hl lo w hU a ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hcast : ∀ c, c = b → exZ c c le_rfl (LD.res c (fun i => lam (a + i))) l =
      exZ b b le_rfl (LD.res b (fun i => lam (a + i))) l := by rintro c rfl; rfl
  rw [hcast (a + b - a) (by omega), Nat.add_sub_cancel_left]
  have hA1 : Antitone (LD.res a lam) := fun i j hij =>
    hlam (show (Fin.castAdd b i) ≤ Fin.castAdd b j from hij)
  have hA2 : Antitone (LD.res b (fun i => lam (a + i))) := fun i j hij =>
    hlam (show (Fin.natAdd a i) ≤ Fin.natAdd a j by rw [Fin.le_def] at hij ⊢; simpa using hij)
  obtain ⟨m₁, hm₁, h₁⟩ := exact_z_specialization a a le_rfl _ hA1 l hl
  obtain ⟨m₂, hm₂, h₂⟩ := exact_z_specialization b b le_rfl _ hA2 l hl
  obtain ⟨m, hm, hden⟩ := hD l w hl
  have hsp : ∀ i j : Fin (a + b), i ≤ j → lam i + j ≤ lam j + w + i := fun i j _ => by
    have h1 := (hU i i.2).2
    have h2 := (hU j j.2).1
    simp only [UnitNormBounds.UN] at h1 h2
    omega
  have hK : ∀ i j : Fin (a + b), LD.res (a + b) lam i ≤ LD.res (a + b) lam j + (w + 1 - (a + b)) := fun i j => by
    have hpos : 0 < a + b := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
    have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ i by simp [Fin.le_def])
    have h3 := hlam (show j ≤ (⟨a + b - 1, by omega⟩ : Fin (a + b)) by rw [Fin.le_def]; have := j.2; simp only; omega)
    simp only [LD.res] at h1 h2 h3 ⊢
    omega
  have hw' : (w + 1 - (a + b)) + (a + b) ≤ w + 1 := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · omega
    · have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
      have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ ⟨a + b - 1, by omega⟩ by simp [Fin.le_def])
      simp only [LD.res] at h1 h2
      omega
  have key := cut_incl hG hA hS hI hN hB hSch hL a b (LD.res (a + b) lam) hlam _ _ _ w _ h₁ h₂ hK hw' hden
  refine Nat.sInf_le ⟨m₁ * m₂ * m ^ (a * b), ?_, fun x hx => ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
      · exact hm₁ h
      · exact hm₂ h
    · exact hm (hl.dvd_of_dvd_pow h)
  · convert key x hx using 3
    rw [pow_add, pow_add, mul_pow, ← pow_mul, mul_comm (Nat.log l w)]
    ring
end GlobalTheory.LeviCut
end
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem lp_lat (hLat : ResLat) (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) (c₁ c₂ : ℕ)
    (hc₁ : ∀ x ∈ dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i)), (c₁ : ℤ) • x ∈ weyl ℤ p p le_rfl (fun i => ν (Fin.castAdd q i)))
    (hc₂ : ∀ x ∈ dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j)), (c₂ : ℤ) • x ∈ weyl ℤ q q le_rfl (fun j => ν (Fin.natAdd p j)))
    (x : dualWeyl ℚ (p + q) (p + q) ν) (hx : x ∈ latV (p + q) ν (dualWeyl ℤ (p + q) (p + q) ν)) :
    ((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x ∈ latV (p + q) ν (weyl ℤ (p + q) (p + q) le_rfl ν) := by
  rw [latV, Submodule.mem_comap] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  rw [GlobalTheory.StdDual.weylEqDualNabla (p + q) (p + q) le_rfl ν hν]
  refine ⟨(((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x).2, fun Q hQ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hQ
  have hgQ : intQ (p + q) (p + q) g ∈ dualWeyl ℚ (p + q) (p + q) ν :=
    dualWeylMap ℤ ℚ (Int.castRingHom ℚ) (p + q) (p + q) ν g hg
  obtain ⟨z, hz⟩ := lp_ten_int p q ν hν c₁ c₂ hc₁ hc₂ _ _ (hLat p q ν g hg) (hLat p q ν f hf)
  refine ⟨z, ?_⟩
  have hK : lpK p q ν *
      (fockQ (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) *
        fockQ (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))) (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j)))) =
      fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) := by
    have h1 := (lpHw_pos (fun i => ν (Fin.castAdd q i))).ne'
    have h2 := (lpHw_pos (fun j => ν (Fin.natAdd p j))).ne'
    rw [lpK]; field_simp
  have hs := lpT_spec p q ν ⟨intQ (p + q) (p + q) g, hgQ⟩ x
  rw [lpBeta_apply] at hs
  change fockQ (intQ (p + q) (p + q) g) (lpT p q ν x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) =
    lpK p q ν * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g)) (resT ℚ p q (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)) at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hfx
  rw [← hfx] at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype, Submodule.coe_smul_of_tower]
  rw [← Int.cast_smul_eq_zsmul ℚ, Formalism.CohomologicalDescent.LR.fock_smul_left, Formalism.CohomologicalDescent.LR.fock_symm, hs, ← hK]
  calc (((c₁ * c₂ : ℕ) : ℤ) : ℚ) * (lpK p q ν * lpTen p q _ _)
      = lpK p q ν * (((c₁ * c₂ : ℕ) : ℚ) * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g))
          (resT ℚ p q (intQ (p + q) (p + q) f))) := by push_cast; ring
    _ = _ := by rw [hz]; ring
end GlobalTheory.LeviCut
end
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem leviProj_of : ResLat → ResHw → ResDer → LeviProj := by
  intro hLat hHw hDer p q ν hν c₁ c₂ hc₁ hc₂
  exact ⟨lpT p q ν, fun c hc d hd hcd => lp_comm hDer p q ν c d hc hd hcd,
    lp_lat hLat p q ν hν c₁ c₂ hc₁ hc₂, fun μ x hx hlt => lp_vanish hDer p q ν μ x hx hlt, lp_hw hHw p q ν hν⟩
end GlobalTheory.LeviCut
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.dualWeylLeviProjectionDenominators_of_hypotheses : GlobalTheory.LeviCut.ResLat → GlobalTheory.LeviCut.ResHw → GlobalTheory.LeviCut.ResDer → GlobalTheory.LeviCut.LeviProj := by
  first | exact @GlobalTheory.LeviCut.leviProj_of | exact GlobalTheory.LeviCut.leviProj_of | (intros; apply GlobalTheory.LeviCut.leviProj_of <;> assumption)
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
theorem resHw_holds : ResHw := by
  intro p q ν hν
  rw [hw, map_prod, Fin.prod_univ_add]
  have e1 : ∀ i : Fin p, resT ℚ p q (lpMinor ℚ ((Fin.castAdd q i : ℕ) + 1) (by omega) (by omega) ^
      (ν (Fin.castAdd q i) - nuNext ν (Fin.castAdd q i))) =
      (lpMinor ℚ ((i : ℕ) + 1) (by omega) (by omega) ^ (ν (Fin.castAdd q i) - nuNext ν (Fin.castAdd q i))) ⊗ₜ[ℚ]
        (1 : MvPolynomial (Fin q × Fin q) ℚ) := by
    intro i
    rw [map_pow, resT_lpMinor_le p q _ _ _ (by simp <;> omega), Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  have e2 : ∀ j : Fin q, resT ℚ p q (lpMinor ℚ ((Fin.natAdd p j : ℕ) + 1) (by omega) (by omega) ^
      (ν (Fin.natAdd p j) - nuNext ν (Fin.natAdd p j))) =
      (lpMinor ℚ p le_rfl le_rfl ^ (ν (Fin.natAdd p j) - nuNext ν (Fin.natAdd p j))) ⊗ₜ[ℚ]
        (lpMinor ℚ ((j : ℕ) + 1) (by omega) (by omega) ^
          ((fun j => ν (Fin.natAdd p j)) j - nuNext (fun j => ν (Fin.natAdd p j)) j)) := by
    intro j
    rw [map_pow, resT_lpMinor_ge' p q _ ((j : ℕ) + 1) _ _ (by omega) (by simp <;> omega),
      Algebra.TensorProduct.tmul_pow, nuNext_natAdd]
  rw [Finset.prod_congr rfl fun i _ => e1 i, Finset.prod_congr rfl fun j _ => e2 j, prod_tmul_prod,
    prod_tmul_prod, Algebra.TensorProduct.tmul_mul_tmul, Finset.prod_const_one, one_mul,
    Finset.prod_pow_eq_pow_sum, hw_first p q ν hν]
  rfl
end GlobalTheory.LeviCut
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.dualWeyl_highest_weight_restriction_blockDiagonal : GlobalTheory.LeviCut.ResHw := by
  first | exact @GlobalTheory.LeviCut.resHw_holds | exact GlobalTheory.LeviCut.resHw_holds | (intros; apply GlobalTheory.LeviCut.resHw_holds <;> assumption)
end
section
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory.LeviCut.GridProof
theorem GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo (h1 : RankOne) (h2 : RankTwo) : GridInv := by
  intro W _ _ a b K D hD hB T hT
  have hcommG : ∀ c < a + b, Commute (D c c) (gridP D K a b a) := by
    intro c hc
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_reverse, List.mem_range] at hi
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range'_1] at hj
    exact commute_diag_rootP hD K hc (by omega) (by omega)
  have hZ : ∀ c < a + b, D c c (gridP D K a b a T) = 0 :=
    fun c hc => zero_of_comm (hcommG c hc) (hT c hc c hc Iff.rfl)
  have hup : ∀ k, k + 1 < a + b → D k (k + 1) (gridP D K a b a T) = 0 := by
    intro k hk
    rcases lt_trichotomy (k + 1) a with hka | hka | hka
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid_pair (P := PZ (a + b) D k) (fun i => rowP D K i a b) k ?_ a (by omega) ?_ T hT0).2
      · exact keeps_rows_pair (rootP D K (k + 1)) (rootP D K k) b a
          (fun j hj1 hj2 => keeps_pair_twist hD hB h2 (by omega) (by omega))
          fun j j' h1 h2 h3 h4 h5 => commute_proj_proj
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) _ _ _ _
      · intro m hm hmk hmk'
        exact keeps_range' _ _ _ fun j h1 h2 =>
          keeps_rootP_far hD K hk (by omega) (by omega) hmk hmk' (by omega) (by omega)
    ·
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      subst hka
      have e : gridP D K (k + 1) (b' + 1) (k + 1) =
          rootP D K k (k + 1) * (rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) := by
        unfold gridP
        rw [grid_succ]
        unfold rowP
        rw [List.range'_succ, List.map_cons, List.prod_cons, mul_assoc]
      have hcommR : ∀ c < k + 1 + (b' + 1), Commute (D c c) (rowP D K k (k + 1 + 1) b') := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hcommG' : ∀ c < k + 1 + (b' + 1), Commute (D c c) (gridP D K (k + 1) (b' + 1) k) := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_reverse, List.mem_range] at hi
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hU : ∀ c < k + 1 + (b' + 1),
          D c c ((rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) T) = 0 := by
        intro c hc
        rw [Module.End.mul_apply]
        exact zero_of_comm (hcommR c hc) (zero_of_comm (hcommG' c hc) (hT c hc c hc Iff.rfl))
      have := (h1 W (k + 1 + (b' + 1)) K D hD hB k (k + 1) (by omega) hk (by omega) _
        (hU k (by omega)) (hU (k + 1) hk)).1
      have e0 : k + 1 - k - 1 = 0 := by omega
      rw [e, Module.End.mul_apply]
      simpa only [rootP, e0] using this
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid (P := PZ (a + b) D k) (fun i => rowP D K i a b) a (fun i hi => ?_) T hT0).2
      exact keeps_range'_pair _ k (keeps_pair_row hD hB h2 hk (by omega)) b a (by omega) (by omega)
        fun m hm1 hm2 h3 h4 => keeps_rootP_far hD K hk (by omega) (by omega) (by omega) (by omega) h3 h4
  have hdown : ∀ k, k + 1 < a + b → D (k + 1) k (gridP D K a b a T) = 0 := fun k hk =>
    (h1 W (a + b) K D hD hB k (k + 1) (by omega) hk (by omega) _ (hZ k (by omega)) (hZ (k + 1) hk)).2 (hup k hk)
  exact fill hD _ hZ hup hdown
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.grid_invariance_of_rank_one_two : GlobalTheory.LeviCut.RankOne → GlobalTheory.LeviCut.RankTwo → GlobalTheory.LeviCut.GridInv := by
  first | exact @GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | exact GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | (intros; apply GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo <;> assumption)
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem adjE_pow (E F H T : Module.End ℚ V) (v : V) (n : ℕ)
    (hEF : E * F - F * E = H) (hHF : H * F - F * H = -(F + F)) (hE : E v = 0) (hv : H v = (n : ℚ) • v)
    (hT : ∀ k : ℕ, 0 < k → T ((F ^ k) v) = 0) :
    ∀ k : ℕ, (∀ i, k < i → (((adj E) ^ k) T) ((F ^ i) v) = 0) ∧
      (((adj E) ^ k) T) ((F ^ k) v) =
        ((-1 : ℚ) ^ k * (k.factorial : ℚ) * ∏ t ∈ Finset.range k, ((n : ℚ) - t)) • T v := by
  have hEp := E_pow E F H v n hEF hHF hE hv
  intro k
  induction k with
  | zero =>
    refine ⟨fun i hi => ?_, by simp⟩
    simpa using hT i hi
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : ∀ y, (((adj E) ^ (k + 1)) T) y = E ((((adj E) ^ k) T) y) - (((adj E) ^ k) T) (E y) := by
      intro y
      rw [pow_succ', Module.End.mul_apply, adj_apply']
      simp [Module.End.mul_apply]
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hstep, hEp, map_smul, ih1 i' (by omega), ih1 (i' + 1) (by omega)]
      simp
    · rw [hstep, hEp, map_smul, ih1 (k + 1) (by omega), ih2, smul_smul, Finset.prod_range_succ,
        Nat.factorial_succ]
      simp only [map_zero, zero_sub]
      rw [← neg_smul]
      congr 1
      push_cast
      ring
end GlobalTheory.LeviCut.StepScalarProof
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem stepScalar : StepScalar := by
  intro V _ _ E F H T v φ n K j hEF hHF hE hv hnK hφ hT
  have hA := adjE_pow E F H T v n hEF hHF hE hv hT
  have hB := phi_adjF_pow F φ hφ
  have hterm : ∀ k : ℕ, φ ((((adj F) ^ k * (adj E) ^ k) T) v) =
      (k.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) * φ (T v) := by
    intro k
    rw [Module.End.mul_apply, hB, (hA k).2, map_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hP : ∏ t ∈ Finset.range (K + 1), ((n : ℚ) - t) = 0 :=
    Finset.prod_eq_zero (i := n) (Finset.mem_range.2 (by omega)) (sub_self _)
  have hS := partial_sum n j K
  simp only [hP, mul_zero, zero_div, add_zero] at hS
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    hterm]
  have hc : ∀ k : ℕ, coef j k * ((k.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) * φ (T v)) =
      (-1 : ℚ) ^ k * (j.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) / ((k + j + 1).factorial : ℚ) *
        φ (T v) := by
    intro k
    have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((k + j + 1).factorial : ℚ) ≠ 0 := by positivity
    simp only [coef]
    field_simp
  simp only [hc, ← Finset.sum_mul]
  rw [mul_comm, ← mul_assoc, hS, one_mul]
end GlobalTheory.LeviCut.StepScalarProof
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.projector_value_highest_weight_vector : GlobalTheory.LeviCut.StepScalar := by
  first | exact @GlobalTheory.LeviCut.StepScalarProof.stepScalar | exact GlobalTheory.LeviCut.StepScalarProof.stepScalar | (intros; apply GlobalTheory.LeviCut.StepScalarProof.stepScalar <;> assumption)
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
open RankOnePf
theorem rankOne : RankOne := by
  intro W _ _ N K D hG hB o q ho hq hoq T hoT hqT
  have hqo : q ≠ o := Ne.symm hoq
  have hH : ∀ x, (D o o - D q q) x = D o o x - D q q x := fun x => rfl
  have hHT : (D o o - D q q) T = 0 := by rw [hH, hoT, hqT, sub_zero]
  have hXY : ∀ w, D o q (D q o w) = D q o (D o q w) + (D o o - D q q) w := by
    intro w
    have e := LinearMap.congr_fun (hG o q q o ho hq hq ho) w
    rw [if_pos (rfl : q = q), if_pos (rfl : o = o)] at e
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at e
    rw [hH]
    exact sub_eq_iff_eq_add'.mp e
  have hHX : ∀ w, (D o o - D q q) (D o q w) = D o q ((D o o - D q q) w) + (2 : ℚ) • D o q w := by
    intro w
    have e1 := LinearMap.congr_fun (hG o o o q ho ho ho hq) w
    rw [if_pos (rfl : o = o), if_neg hqo] at e1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, sub_zero] at e1
    have e2 := LinearMap.congr_fun (hG q q o q hq hq ho hq) w
    rw [if_neg hqo, if_pos (rfl : q = q)] at e2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, zero_sub, LinearMap.neg_apply] at e2
    rw [hH, hH, map_sub, sub_eq_iff_eq_add'.mp e1, sub_eq_iff_eq_add'.mp e2]
    module
  have hHY : ∀ w, (D o o - D q q) (D q o w) = D q o ((D o o - D q q) w) - (2 : ℚ) • D q o w := by
    intro w
    have e1 := LinearMap.congr_fun (hG o o q o ho ho hq ho) w
    rw [if_neg hoq, if_pos (rfl : o = o)] at e1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, zero_sub, LinearMap.neg_apply] at e1
    have e2 := LinearMap.congr_fun (hG q q q o hq hq hq ho) w
    rw [if_pos (rfl : q = q), if_neg hoq] at e2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, sub_zero] at e2
    rw [hH, hH, map_sub, sub_eq_iff_eq_add'.mp e1, sub_eq_iff_eq_add'.mp e2]
    module
  constructor
  ·
    have hterm : ∀ m : ℕ, D o q ((D q o ^ (m + 1)) ((D o q ^ (m + 1)) T)) =
        (D q o ^ (m + 1)) ((D o q ^ (m + 1 + 1)) T) +
          (((m + 1) * (m + 1 + 1) : ℕ) : ℚ) • (D q o ^ m) ((D o q ^ (m + 1)) T) := by
      intro m
      have hx : D o q ((D o q ^ (m + 1)) T) = (D o q ^ (m + 1 + 1)) T := by
        rw [pow_succ' (D o q) (m + 1), Module.End.mul_apply]
      rw [rankOne_X_Y_pow _ _ _ hXY hHY, rankOne_H_X_pow _ _ hHX, hHT, map_zero, zero_add, hx,
        map_smul]
      push_cast
      module
    have hsum : ∀ n : ℕ, D o q (∑ k ∈ Finset.range (n + 1), coef 0 k • (D q o ^ k) ((D o q ^ k) T)) =
        coef 0 n • (D q o ^ n) ((D o q ^ (n + 1)) T) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, map_smul, hterm n]
        have hc := rankOne_coef_succ n
        rw [show coef 0 n = -(coef 0 (n + 1) * (((n + 1) * (n + 1 + 1) : ℕ) : ℚ)) by rw [hc, neg_neg]]
        module
    have hXK : (D o q ^ (K + 1)) T = 0 := by
      refine hB o ho q hq ((2 * (K + 1) : ℕ) : ℤ) _ ?_ (by push_cast; omega)
      have h := rankOne_H_X_pow _ _ hHX (K + 1) T
      rw [hHT, map_zero, zero_add, hH] at h
      rw [Int.cast_natCast]
      exact h
    have hp : proj K 0 (D o q) (D q o) T =
        ∑ k ∈ Finset.range (K + 1), coef 0 k • (D q o ^ k) ((D o q ^ k) T) := by
      simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    rw [hp, hsum K, hXK, map_zero, smul_zero]
  ·
    intro hXT
    have hYterm : ∀ k : ℕ, D o q ((D q o ^ (k + 1)) T) = -((((k + 1) * k : ℕ) : ℚ)) • (D q o ^ k) T := by
      intro k
      rw [rankOne_X_Y_pow _ _ _ hXY hHY, hXT, hHT, map_zero, map_zero, smul_zero, add_zero, zero_sub,
        neg_smul]
    have hYK : (D q o ^ (K + 1)) T = 0 := by
      refine hB q hq o ho ((2 * (K + 1) : ℕ) : ℤ) _ ?_ (by push_cast; omega)
      have h := rankOne_H_Y_pow _ _ hHY (K + 1) T
      rw [hHT, map_zero, zero_sub, hH] at h
      rw [Int.cast_natCast, ← neg_sub, h, neg_neg]
    have hdesc : ∀ d i : ℕ, i + d = K → (D q o ^ (i + 1)) T = 0 := by
      intro d
      induction d with
      | zero =>
        intro i hi
        rw [add_zero] at hi
        subst hi
        exact hYK
      | succ d ih =>
        intro i hi
        have h2 := ih (i + 1) (by omega)
        have h3 := hYterm (i + 1)
        rw [h2, map_zero] at h3
        rcases smul_eq_zero.mp h3.symm with h | h
        · exfalso
          have : ((((i + 1 + 1) * (i + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
          exact this (neg_eq_zero.mp h)
        · exact h
    have := hdesc K 0 (by omega)
    simpa using this
end GlobalTheory.LeviCut
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rank_one_projector_weight_zero_invariance : GlobalTheory.LeviCut.RankOne := by
  first | exact @GlobalTheory.LeviCut.rankOne | exact GlobalTheory.LeviCut.rankOne | (intros; apply GlobalTheory.LeviCut.rankOne <;> assumption)
end
section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
noncomputable section
namespace GlobalTheory.LeviCut
theorem exCut : Formalism.CohomologicalDescent.E.ExCut :=
  ExCut₂ (GlobalTheory.T.grid_invariance_of_rank_one_two GlobalTheory.T.rank_one_projector_weight_zero_invariance GlobalTheory.T.rank_two_consecutive_projector_invariance) GlobalTheory.T.adjoint_action_endomorphism_weight_bound (GlobalTheory.T.projectorGridScalar_of_projectorScalar GlobalTheory.T.projector_value_highest_weight_vector) GlobalTheory.T.projector_grid_denominator_bound
    GlobalTheory.T.dualWeylModuleStructureGl_proof GlobalTheory.T.dualWeylWeightSpreadBound_proof GlobalTheory.T.dualWeyl_schur_endomorphism
    (GlobalTheory.T.dualWeylLeviProjectionDenominators_of_hypotheses (GlobalTheory.T.dualWeylRestrictionLatticeTensor_of_substitutionStable GlobalTheory.T.dualWeylLattice_subst_increasing_map_stable) GlobalTheory.T.dualWeyl_highest_weight_restriction_blockDiagonal GlobalTheory.T.dualWeyl_restriction_rowOperators) GlobalTheory.T.beta_integral_denominator_bound
end GlobalTheory.LeviCut
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
private theorem res_extN {n : ℕ} (ν : Fin n → ℕ) : Formalism.CohomologicalDescent.LD.res n (extN ν) = ν := by
  funext i
  simp [Formalism.CohomologicalDescent.LD.res, extN, i.2]
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
private theorem exZ_le_of_width {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν) (w : ℕ)
    (hw : ∀ a : Fin n, ν a + (n - 1 - a) ≤ w) (l : ℕ) (hl : l.Prime) :
    Formalism.CohomologicalDescent.LA.exZ n n le_rfl ν l ≤ n.choose 2 * Nat.log l w ∧
      (w < l → Formalism.CohomologicalDescent.LA.exZ n n le_rfl ν l = 0) := by
  have hanti : Antitone (Formalism.CohomologicalDescent.LD.res n (extN ν)) := by rw [res_extN]; exact hν
  have hI : ∀ a < n, (0 : ℤ) ≤ Formalism.CohomologicalDescent.UnitNormBounds.UN n (extN ν) a ∧
      Formalism.CohomologicalDescent.UnitNormBounds.UN n (extN ν) a ≤ 0 + (w : ℤ) := by
    intro a ha
    have h := hw ⟨a, ha⟩
    simp only [Formalism.CohomologicalDescent.UnitNormBounds.UN, extN, ha, dif_pos]
    simp only at h
    constructor <;> omega
  have h := Formalism.CohomologicalDescent.E.exIntervalLt_of_exCut GlobalTheory.LeviCut.exCut n (extN ν) hanti l hl 0 w hI
  rwa [res_extN] at h
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
private theorem exists_prod_bound (w A : ℕ) (e : ℕ → ℕ)
    (he : ∀ p : ℕ, p.Prime → e p ≤ A * Nat.log p w ∧ (w < p → e p = 0)) :
    ∃ Dn : ℕ, 0 < Dn ∧ (∀ p : ℕ, p.Prime → p ^ e p ∣ Dn) ∧
      Real.log Dn ≤ (A : ℝ) * w * Real.log w := by
  classical
  set S := (Finset.range (w + 1)).filter Nat.Prime with hS
  refine ⟨∏ p ∈ S, p ^ e p, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  · intro p hp
    by_cases hpw : p ≤ w
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
    · rw [(he p hp).2 (by omega), pow_zero]
      exact one_dvd _
  · rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        have := (Finset.mem_filter.1 hp).2.pos
        exact_mod_cast (pow_pos this (e p)).ne')]
    have hterm : ∀ p ∈ S, Real.log ((p ^ e p : ℕ) : ℝ) ≤ A * Real.log w := by
      intro p hp
      have hp' := (Finset.mem_filter.1 hp).2
      have hpw : p ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1)
      have hw0 : w ≠ 0 := by have := hp'.two_le; omega
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : (e p : ℝ) ≤ A * Nat.log p w := by exact_mod_cast (he p hp').1
      have h2 : (Nat.log p w : ℝ) * Real.log p ≤ Real.log w := by
        have h3 := Nat.pow_log_le_self p hw0
        rw [← Real.log_pow]
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
        apply Real.log_le_log (by positivity)
        exact_mod_cast h3
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
      calc (e p : ℝ) * Real.log p ≤ (A * Nat.log p w) * Real.log p := mul_le_mul_of_nonneg_right h1 hlogp
        _ = A * ((Nat.log p w : ℝ) * Real.log p) := by ring
        _ ≤ A * Real.log w := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hcard : S.card ≤ w := by
      calc S.card ≤ (Finset.Icc 1 w).card := Finset.card_le_card (fun p hp => by
              have h1 := Finset.mem_filter.1 hp
              have h2 := h1.2.one_lt
              have h3 := Finset.mem_range.1 h1.1
              rw [Finset.mem_Icc]
              omega)
        _ = w := by simp
    have hlw : 0 ≤ Real.log w := Real.log_natCast_nonneg w
    calc ∑ p ∈ S, Real.log ((p ^ e p : ℕ) : ℝ) ≤ ∑ p ∈ S, (A : ℝ) * Real.log w := Finset.sum_le_sum hterm
      _ = S.card * (A * Real.log w) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ w * (A * Real.log w) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hlw)
          exact_mod_cast hcard
      _ = A * w * Real.log w := by ring
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
private theorem natW_anti' {n : ℕ} (l : Formalism.BasicNotions.DomWeight n) : Antitone l.natW := fun i j hij => by
  unfold Formalism.BasicNotions.DomWeight.natW
  exact Int.toNat_le_toNat (by have := l.anti hij; omega)
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
private theorem natW_wtOf_add_le (n : ℕ) (E : Finset ℚ) (lo hi : ℝ) (hE : ∀ x ∈ E, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ hi) (w : ℕ)
    (hw : hi - lo ≤ w) (hn : n - 1 ≤ w) (a : Fin n) :
    (GlobalTheory.FunObj.wtOf n E).natW a + (n - 1 - a) ≤ w := by
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.2
  have ha := a.2
  unfold GlobalTheory.FunObj.wtOf
  split_ifs with h
  · obtain ⟨z, hz⟩ := GlobalTheory.SignedHC.highestWeight_int h.1 h.2 a
    obtain ⟨z', hz'⟩ := GlobalTheory.SignedHC.highestWeight_int h.1 h.2 ⟨n - 1, by omega⟩
    simp only [Formalism.BasicNotions.DomWeight.natW, Formalism.BasicNotions.DomWeight.detShift, dif_pos hpos, hz, hz', Int.floor_intCast]
    have e1 : (z : ℚ) = GlobalTheory.SignedHC.descEnum E h.1 a - (((n : ℚ) - 1) / 2 - ((a : ℕ) : ℚ)) := hz.symm
    have e2 : (z' : ℚ) = GlobalTheory.SignedHC.descEnum E h.1 ⟨n - 1, by omega⟩ -
        (((n : ℚ) - 1) / 2 - ((n - 1 : ℕ) : ℚ)) := hz'.symm
    have e1R : (z : ℝ) = (GlobalTheory.SignedHC.descEnum E h.1 a : ℝ) - (((n : ℝ) - 1) / 2 - ((a : ℕ) : ℝ)) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e1
      push_cast at this
      exact this
    have e2R : (z' : ℝ) = (GlobalTheory.SignedHC.descEnum E h.1 ⟨n - 1, by omega⟩ : ℝ) -
        (((n : ℝ) - 1) / 2 - ((n - 1 : ℕ) : ℝ)) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e2
      push_cast at this
      exact this
    have m1 := hE _ (GlobalTheory.SignedHC.descEnum_mem E h.1 a)
    have m2 := hE _ (GlobalTheory.SignedHC.descEnum_mem E h.1 ⟨n - 1, by omega⟩)
    have c1 : ((n - 1 - (a : ℕ) : ℕ) : ℝ) + 1 + ((a : ℕ) : ℝ) = n := by
      have : n - 1 - (a : ℕ) + 1 + (a : ℕ) = n := by omega
      exact_mod_cast this
    have c2 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    have key : (((z - z' : ℤ) : ℝ)) + ((n - 1 - (a : ℕ) : ℕ) : ℝ) ≤ w := by
      push_cast
      linarith [m1.1, m1.2, m2.1, m2.2]
    have key' : (z - z') + ((n - 1 - (a : ℕ) : ℕ) : ℤ) ≤ w := by exact_mod_cast key
    omega
  · simp only [Formalism.BasicNotions.DomWeight.natW, Formalism.BasicNotions.DomWeight.detShift, Pi.zero_apply, dite_eq_ite, ite_self,
      sub_zero, Int.toNat_zero, zero_add]
    omega
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset GlobalTheory.SignedHC
private theorem rank_top {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) :
    (G.V (.top D.R.m)).rank = bigN D := by
  have hm := D.R.two_le_m
  have key : ∀ j, 1 ≤ j → j ≤ D.R.m → (G.V (.top j)).rank = rankX D j := by
    intro j h1 h2
    cases j with
    | zero => omega
    | succ j => exact (G.sp.X_is (j + 1) h1 h2).rank
  rw [key D.R.m (by omega) le_rfl]
  have hk := D.R.m_add_three_le_k
  have hr : D.R.r + 1 = D.R.k + D.R.m := by unfold Ranks.r; omega
  simp only [rankX, rankP, nRk, bigN, sLen]
  rw [show D.R.r + 6 - 1 = D.R.r + 5 by omega, hr]
  ring
end GlobalTheory.FinSize
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
private theorem exponent_bound : ∃ CF0 : ℝ, ∀ CF : ℝ, CF0 ≤ CF → ∃ K0 : ℝ, ∀ ε : ℝ, ∃ x₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε → x₀ ≤ large₂.sc.x →
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 T : Type) (A : FamIn D.what₂.LL Γ Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), HidaSetting large₂ R F →
      ∀ ch : Choice R, ch.Is → ch.AtScale CF large₂.sc.b →
        1 ≤ large₂.sc.b ∧ ∃ Dn : ℕ, 0 < Dn ∧
          (∀ p : ℕ, p.Prime → p ^ (∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p) ∣ Dn) ∧
          Real.log Dn ≤ K0 * D.R.f * (bigN D : ℝ) ^ 2 * large₂.sc.b * Real.log large₂.sc.b := by
  refine ⟨0, fun CF _ => ⟨100, fun ε => ⟨0, ?_⟩⟩⟩
  intro D large₂ _ _ Γ _ _ Pl0 T A Ks _ _ _ R F hS ch _ hch
  have hch' : ch.sc = ⟨1, CF, large₂.sc.b⟩ := hch
  have hsc : ch.sc.cGap = 1 := by rw [hch']
  have hsize := hS.size
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSc, -, -⟩ := hS.size
  have hm2 := D.R.two_le_m
  have hga : 2 * bigN D ^ 3 + 2 * sLen D + 3 ≤ gap D 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN3 : bigN D ≤ bigN D ^ 3 := Nat.le_self_pow (by norm_num) _
  have hNga : (bigN D : ℝ) + 3 ≤ (gap D 1 : ℝ) := by exact_mod_cast (by omega : bigN D + 3 ≤ gap D 1)
  have hm1 : (3 : ℝ) ≤ (D.R.m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hm2
    linarith
  have hN0 : (0 : ℝ) ≤ (bigN D : ℝ) := Nat.cast_nonneg _
  have hγ3 : (3 : ℝ) ≤ (gap D 1 : ℝ) := by linarith
  have hmγ : (gap D 1 : ℝ) ≤ ((D.R.m : ℝ) + 1) * (gap D 1 : ℝ) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h9 : (3 : ℝ) * 3 ≤ ((D.R.m : ℝ) + 1) * (gap D 1 : ℝ) := mul_le_mul hm1 hγ3 (by norm_num) (by linarith)
  have hScpos := large₂.Sc_pos
  have hb9 : 9 ≤ large₂.sc.b := by linarith
  have hbN : (bigN D : ℝ) ≤ large₂.sc.b := by linarith
  set b := large₂.sc.b with hb
  have hn : (ch.G.V (.top D.R.m)).rank = bigN D := rank_top ch.G
  set W : ℕ := ⌈8 * b⌉₊ with hW
  have hW1 : 8 * b ≤ (W : ℝ) := Nat.le_ceil _
  have hW2 : (W : ℝ) < 8 * b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnW : (ch.G.V (.top D.R.m)).rank - 1 ≤ W := by
    have h1 : ((ch.G.V (.top D.R.m)).rank : ℝ) ≤ W := by rw [hn]; linarith
    have h2 : (ch.G.V (.top D.R.m)).rank ≤ W := by exact_mod_cast h1
    omega
  have hwidth : ∀ (τ : D.what₂.Tau) (a : Fin (ch.G.V (.top D.R.m)).rank),
      (wt ch.G (.top D.R.m) τ).natW a + ((ch.G.V (.top D.R.m)).rank - 1 - a) ≤ W := by
    intro τ a
    exact natW_wtOf_add_le (ch.G.V (.top D.R.m)).rank
      (GlobalTheory.SignedHC.entries (Node.par D ch.sc.cGap (.top D.R.m) τ)) (-(6 * b)) (2 * b)
      (entries_top_bound D large₂ hsize τ _ hsc) W (by linarith) hnW a
  have hex : ∀ p : ℕ, p.Prime →
      (∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p) ≤
        (Fintype.card D.what₂.Tau * ((ch.G.V (.top D.R.m)).rank).choose 2) * Nat.log p W ∧
      (W < p → (∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p) = 0) := by
    intro p hp
    have hτ := fun τ => exZ_le_of_width _ (natW_anti' (wt ch.G (.top D.R.m) τ)) W (hwidth τ) p hp
    constructor
    · calc (∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p)
          ≤ ∑ _τ : D.what₂.Tau, ((ch.G.V (.top D.R.m)).rank).choose 2 * Nat.log p W :=
            Finset.sum_le_sum fun τ _ => (hτ τ).1
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
    · intro hWp
      exact Finset.sum_eq_zero fun τ _ => (hτ τ).2 hWp
  obtain ⟨Dn, h0, hdvd, hlog⟩ := exists_prod_bound W _
    (fun p => ∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p) hex
  refine ⟨by linarith, Dn, h0, hdvd, ?_⟩
  have hA : ((Fintype.card D.what₂.Tau * ((ch.G.V (.top D.R.m)).rank).choose 2 : ℕ) : ℝ) ≤
      (D.R.f : ℝ) * (bigN D : ℝ) ^ 2 := by
    have h1 : ((ch.G.V (.top D.R.m)).rank).choose 2 ≤ (ch.G.V (.top D.R.m)).rank ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : Fintype.card D.what₂.Tau * ((ch.G.V (.top D.R.m)).rank).choose 2 ≤ D.R.f * bigN D ^ 2 := by
      rw [D.what₂.card_Tau, ← hn]
      exact Nat.mul_le_mul_left _ h1
    exact_mod_cast h2
  have hWb : (W : ℝ) ≤ 9 * b := by linarith
  have hW0 : (0 : ℝ) < W := by linarith
  have hlogW : Real.log W ≤ 2 * Real.log b := by
    have h1 : Real.log W ≤ Real.log (9 * b) := Real.log_le_log hW0 hWb
    have h2 : Real.log (9 * b) = Real.log 9 + Real.log b := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 9 ≤ Real.log b := Real.log_le_log (by norm_num) hb9
    linarith
  have hlogW0 : 0 ≤ Real.log W := Real.log_natCast_nonneg W
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hP : 0 ≤ (D.R.f : ℝ) * (bigN D : ℝ) ^ 2 := by positivity
  have s1 : ((Fintype.card D.what₂.Tau * ((ch.G.V (.top D.R.m)).rank).choose 2 : ℕ) : ℝ) * W ≤
      ((D.R.f : ℝ) * (bigN D : ℝ) ^ 2) * (9 * b) :=
    mul_le_mul hA hWb (Nat.cast_nonneg _) hP
  have s2 := mul_le_mul s1 hlogW hlogW0 (mul_nonneg hP (by linarith))
  have hQ : 0 ≤ (D.R.f : ℝ) * (bigN D : ℝ) ^ 2 * b * Real.log b := mul_nonneg (mul_nonneg hP (by linarith)) hlogb
  calc Real.log Dn ≤ _ := hlog
    _ ≤ _ := s2
    _ = 18 * ((D.R.f : ℝ) * (bigN D : ℝ) ^ 2 * b * Real.log b) := by ring
    _ ≤ 100 * ((D.R.f : ℝ) * (bigN D : ℝ) ^ 2 * b * Real.log b) := by linarith
    _ = 100 * (D.R.f : ℝ) * (bigN D : ℝ) ^ 2 * b * Real.log b := by ring
end GlobalTheory.FinSize
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∃ CF0 : ℝ, ∀ CF : ℝ, CF0 ≤ CF → ∃ K0 : ℝ, ∀ ε : ℝ, ∃ x₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε → x₀ ≤ large₂.sc.x →
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 T : Type) (A : FamIn D.what₂.LL Γ Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), HidaSetting large₂ R F →
      ∀ ch : Choice R, ch.Is → ch.AtScale CF large₂.sc.b →
        1 ≤ large₂.sc.b ∧ ∃ Dn : ℕ, 0 < Dn ∧
          (∀ p : ℕ, p.Prime → p ^ (∑ τ, Formalism.CohomologicalDescent.LA.exZ _ _ le_rfl (wt ch.G (.top D.R.m) τ).natW p) ∣ Dn) ∧
          Real.log Dn ≤ K0 * D.R.f * (bigN D : ℝ) ^ 2 * large₂.sc.b * Real.log large₂.sc.b := by
  exact GlobalTheory.FinSize.exponent_bound
