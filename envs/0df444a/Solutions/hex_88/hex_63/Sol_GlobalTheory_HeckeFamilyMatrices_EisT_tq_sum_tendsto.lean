-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.tq_sum_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:10.426238+00:00
-- url     : https://prove2.me/submissions/9f375e6d-cd24-4135-8b25-2f7187ec7066

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_card_dvd_col_eq_one
import Theorems.hex_82.hex_12.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_tendsto_slash_upper
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_tendsto_slash_valueAtInfty
import Theorems.hex_43.hex_69.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_slash_decomp
import Theorems.hex_49.hex_44.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_T_zpow_mem_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l : ℕ) (k : ℤ) (q : ℕ) (hq : q.Prime) (hN : 0 < N) (hl : 0 < l)
    (hqM : ((N * l : ℕ) : ℤ) ∣ (q : ℤ) - 1) (σ : SL(2, ℤ)) (hσ : σ ∈ Lev N l)
    (f : ModularForm (Lev N l) k) (γ : SL(2, ℤ)) :
    Tendsto (TqF k q σ ⇑f ∣[k] γ) atImInfty
      (𝓝 (((1 : ℂ) + (q : ℂ) ^ (k - 1)) * valueAtInfty (⇑f ∣[k] γ))) := by
  have hM : 0 < N * l := Nat.mul_pos hN hl
  set c := valueAtInfty (⇑f ∣[k] γ)
  have hF := tendsto_slash_valueAtInfty N l k hN hl f γ
  let u : Fin (q + 1) → SL(2, ℤ) := fun i => if (i : ℕ) < q then ModularGroup.T ^ ((i : ℕ) : ℤ) else σ
  have hu : ∀ i, u i ∈ Lev N l := fun i => by
    by_cases h : (i : ℕ) < q
    · simp only [u, h, if_true]; exact T_zpow_mem_lev N l _
    · simp only [u, h, if_false]; exact hσ
  have hdet : ∀ i, (tqFam q σ i).det = q := fun i => by
    by_cases h : (i : ℕ) < q
    · simp [tqFam, h, Matrix.det_fin_two_of]
    · simp [tqFam, h, Matrix.det_mul, dg, Matrix.det_fin_two_of, mat]
  have hqM' : (N : ℤ) * l ∣ (q : ℤ) - 1 := by exact_mod_cast hqM
  have hcong : ∀ i a b, ((N * l : ℕ) : ℤ) ∣ tqFam q σ i a b - mat (u i) a b := fun i a b => by
    by_cases h : (i : ℕ) < q
    · simp only [tqFam, u, h, if_true, mat, ModularGroup.coe_T_zpow]
      fin_cases a <;> fin_cases b <;> simp [hqM']
    · simp only [tqFam, u, h, if_false]
      fin_cases a <;> fin_cases b <;>
        simp [mat, dg, Matrix.mul_apply, Fin.sum_univ_two, ← mul_sub_one, Dvd.dvd.mul_left hqM']
  have hdec := fun i => slash_decomp N l k q hq hM hqM f (tqFam q σ i) (u i) (hu i) (hdet i) (hcong i) γ
  choose b hb using hdec
  classical
  let P : Fin (q + 1) → Prop := fun i => (q : ℤ) ∣ (tqFam q σ i * mat γ) 0 0 ∧ (q : ℤ) ∣ (tqFam q σ i * mat γ) 1 0
  let v : Fin (q + 1) → ℂ := fun i => if P i then (q : ℂ) ^ (k - 1) * c else (q : ℂ)⁻¹ * c
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hterm : ∀ i, Tendsto ((⇑f ∣[k] toGL (tqFam q σ i)) ∣[k] γ) atImInfty (𝓝 (v i)) := fun i => by
    rw [hb i]
    by_cases h : P i
    · have := tendsto_slash_upper k _ c q (b i) 1 (by exact_mod_cast hq.pos) one_pos hF
      simp only [P] at h
      simp only [v, P, h, and_self, if_true]
      convert this using 2
      push_cast; simp
    · have := tendsto_slash_upper k _ c 1 (b i) q one_pos (by exact_mod_cast hq.pos) hF
      simp only [P] at h
      simp only [v, P, h, if_false]
      convert this using 2
      push_cast
      rw [one_mul, ← zpow_add₀ hq0, show k - 1 + -k = -1 by ring, zpow_neg_one]
  have hsum : TqF k q σ ⇑f ∣[k] γ = ∑ i, (⇑f ∣[k] toGL (tqFam q σ i)) ∣[k] γ := by
    simp [TqF, hkF, SlashAction.sum_slash]
  rw [hsum]
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin (q + 1))) (fun i _ => hterm i)
  refine (hlim.congr (fun τ => by simp)).mono_right (le_of_eq (congrArg _ ?_))
  have hcard := card_dvd_col_eq_one q σ γ hq
  have hcard2 : (Finset.univ.filter fun i : Fin (q + 1) => ¬ P i).card = q := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (q + 1)))) P
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [P] at this ⊢
    omega
  simp only [v]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, hcard2]
  simp only [nsmul_eq_mul, Nat.cast_one, one_mul]
  field_simp
  ring
end GlobalTheory.HeckeFamilyMatrices.EisT
