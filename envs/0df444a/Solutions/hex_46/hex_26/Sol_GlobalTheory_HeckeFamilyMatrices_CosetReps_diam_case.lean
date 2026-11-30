-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:40.284592+00:00
-- url     : https://prove2.me/submissions/8c892404-d6ce-4738-a592-242f82509fdb

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_slMk_mem_lev
import Theorems.hex_9e.hex_84.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk
section
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
private lemma sl2_entry_det_eq_one (g : SL(2, ℤ)) : mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h
end GlobalTheory.HeckeFamilyMatrices.CosetReps
end

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l q : ℕ} (hq0 : q ≠ 0) (hqN : IsUnit (q : ZMod N)) (hql : IsUnit (q : ZMod l))
    (σ : SL(2, ℤ)) (hσ : IsDiam N l (q : ZMod N) σ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = q) (ha : ((M 0 0 : ℤ) : ZMod N) = 1)
    (hc : ((M 1 0 : ℤ) : ZMod N) = 0) (hcl : ((M 1 0 : ℤ) : ZMod l) = 0)
    (hqa : (q : ℤ) ∣ M 0 0) (hqc : (q : ℤ) ∣ M 1 0) :
    ∃ γ : SL(2, ℤ), γ ∈ Lev N l ∧ M = mat γ * (mat σ * dg q 1) := by
  obtain ⟨a', ha'⟩ := hqa
  obtain ⟨c', hc'⟩ := hqc
  have hσd := sl2_entry_det_eq_one σ
  obtain ⟨hs10N, hs10l, hs11, -⟩ := diam_facts hσ
  have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  have hK : a' * M 1 1 - M 0 1 * c' = 1 := by
    apply mul_left_cancel₀ hq0'
    linear_combination hdet - M 1 1 * ha' + M 0 1 * hc'
  have hg : (a' * mat σ 1 1 - M 0 1 * mat σ 1 0) * (-(c' * mat σ 0 1) + M 1 1 * mat σ 0 0) -
      (-(a' * mat σ 0 1) + M 0 1 * mat σ 0 0) * (c' * mat σ 1 1 - M 1 1 * mat σ 1 0) = 1 := by
    linear_combination (a' * M 1 1 - M 0 1 * c') * hσd + hK
  have ha'N := congrArg (Int.cast : ℤ → ZMod N) ha'
  have hc'N := congrArg (Int.cast : ℤ → ZMod N) hc'
  push_cast at ha'N hc'N
  have hc'l : ((c' : ℤ) : ZMod l) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod l) hc'
    push_cast at e
    rw [e] at hcl
    exact hql.mul_right_eq_zero.1 hcl
  have hA : ((a' * mat σ 1 1 - M 0 1 * mat σ 1 0 : ℤ) : ZMod N) = 1 := by
    push_cast
    linear_combination ((a' : ℤ) : ZMod N) * hs11 - ((M 0 1 : ℤ) : ZMod N) * hs10N - ha'N + ha
  have hC : ((c' * mat σ 1 1 - M 1 1 * mat σ 1 0 : ℤ) : ZMod N) = 0 := by
    push_cast
    linear_combination ((c' : ℤ) : ZMod N) * hs11 - ((M 1 1 : ℤ) : ZMod N) * hs10N - hc'N + hc
  have hCl : ((c' * mat σ 1 1 - M 1 1 * mat σ 1 0 : ℤ) : ZMod l) = 0 := by
    push_cast
    linear_combination ((mat σ 1 1 : ℤ) : ZMod l) * hc'l - ((M 1 1 : ℤ) : ZMod l) * hs10l
  have hD : ((-(c' * mat σ 0 1) + M 1 1 * mat σ 0 0 : ℤ) : ZMod N) = 1 := by
    have e := congrArg (Int.cast : ℤ → ZMod N) hg
    have hA' := hA
    have hC' := hC
    push_cast at e hA' hC' ⊢
    linear_combination e - (-(((c' : ℤ) : ZMod N) * ((mat σ 0 1 : ℤ) : ZMod N)) + ((M 1 1 : ℤ) : ZMod N) * ((mat σ 0 0 : ℤ) : ZMod N)) * hA' +
      (-(((a' : ℤ) : ZMod N) * ((mat σ 0 1 : ℤ) : ZMod N)) + ((M 0 1 : ℤ) : ZMod N) * ((mat σ 0 0 : ℤ) : ZMod N)) * hC'
  refine ⟨slMk _ _ _ _ hg, slMk_mem_lev hg hA hD hC hCl, ?_⟩
  rw [mat_slMk]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ha' - (q : ℤ) * a' * hσd
  · linear_combination -(M 0 1) * hσd
  · linear_combination hc' - (q : ℤ) * c' * hσd
  · linear_combination -(M 1 1) * hσd
end GlobalTheory.HeckeFamilyMatrices.CosetReps
