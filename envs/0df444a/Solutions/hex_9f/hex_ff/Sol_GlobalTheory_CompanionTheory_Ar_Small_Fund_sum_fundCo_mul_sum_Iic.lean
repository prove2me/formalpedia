-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Fund.sum_fundCo_mul_sum_Iic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:05:53.967254+00:00
-- url     : https://prove2.me/submissions/391d234f-3502-4086-8dae-120ae96c2486

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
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


section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small.Fund
private theorem abel_range (F B : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (F i - F (i + 1)) * ∑ k ∈ Finset.range (i + 1), B k + F M * ∑ k ∈ Finset.range M, B k =
      ∑ k ∈ Finset.range M, F k * B k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => F k * B k), ← ih, Finset.sum_range_succ B M]
    ring
end GlobalTheory.CompanionTheory.Ar.Small.Fund
end
end

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Fund
namespace GlobalTheory.CompanionTheory.Ar.Small.Fund
theorem _root_.solution {N : ℕ} (f B : Fin N → ℝ) :
    ∑ i, fundCo f i * ∑ k ∈ Finset.Iic i, B k = ∑ k, f k * B k := by
  classical
  let F : ℕ → ℝ := fun j => if h : j < N then f ⟨j, h⟩ else 0
  let B' : ℕ → ℝ := fun j => if h : j < N then B ⟨j, h⟩ else 0
  have hF : ∀ i : Fin N, F i = f i := fun i => by simp [F, i.2]
  have hB : ∀ i : Fin N, B' i = B i := fun i => by simp [B', i.2]
  have hFN : F N = 0 := by simp [F]
  have hco : ∀ i : Fin N, fundCo f i = F i - F (i + 1) := fun i => by
    simp only [fundCo, hF]
    congr 1
  have hI : ∀ i : Fin N, ∑ k ∈ Finset.Iic i, B k = ∑ k ∈ Finset.range ((i : ℕ) + 1), B' k := by
    intro i
    symm
    refine Finset.sum_bij' (fun j hj => (⟨j, by have := Finset.mem_range.1 hj; have := i.2; omega⟩ : Fin N))
      (fun k _ => (k : ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Iic, Fin.le_def]
      have := Finset.mem_range.1 hj
      omega
    · intro k hk
      have : (k : ℕ) ≤ i := Fin.le_def.1 (Finset.mem_Iic.1 hk)
      exact Finset.mem_range.2 (by omega)
    · intro j hj; rfl
    · intro k hk; rfl
    · intro j hj
      have h1 : j < N := by have := Finset.mem_range.1 hj; have := i.2; omega
      simp [B', h1]
  have h := abel_range F B' N
  rw [hFN, zero_mul, add_zero] at h
  simp only [hco, hI]
  rw [Fin.sum_univ_eq_sum_range (fun i => (F i - F (i + 1)) * ∑ k ∈ Finset.range (i + 1), B' k) N, h,
    ← Fin.sum_univ_eq_sum_range (fun k => F k * B' k) N]
  exact Finset.sum_congr rfl fun k _ => by rw [hF, hB]
end GlobalTheory.CompanionTheory.Ar.Small.Fund
