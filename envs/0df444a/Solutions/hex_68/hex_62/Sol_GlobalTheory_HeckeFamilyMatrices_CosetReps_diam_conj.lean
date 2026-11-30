-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:43.377131+00:00
-- url     : https://prove2.me/submissions/9615236e-206a-446d-8bc8-c21d36b9a422

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_lev_iff
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_9e.hex_84.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_facts
import Theorems.hex_2e.hex_2a.Thm_P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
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
theorem _root_.solution {N l : ℕ} {d : ZMod N} {σ : SL(2, ℤ)} (hσ : IsDiam N l d σ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Lev N l) : σ * γ * σ⁻¹ ∈ Lev N l := by
  obtain ⟨hs10N, hs10l, -, -⟩ := diam_facts hσ
  have eN := congrArg (Int.cast : ℤ → ZMod N) (sl2_entry_det_eq_one σ)
  push_cast at eN
  rw [lev_iff] at hγ ⊢
  obtain ⟨g00, g11, g10, g10l⟩ := hγ
  have hinv : mat σ⁻¹ = !![mat σ 1 1, -mat σ 0 1; -mat σ 1 0, mat σ 0 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  have hP00 : mat (σ * γ * σ⁻¹) 0 0 = (mat σ 0 0 * mat γ 0 0 + mat σ 0 1 * mat γ 1 0) * mat σ 1 1 -
      (mat σ 0 0 * mat γ 0 1 + mat σ 0 1 * mat γ 1 1) * mat σ 1 0 := by
    rw [mat_mul', mat_mul', hinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hP10 : mat (σ * γ * σ⁻¹) 1 0 = (mat σ 1 0 * mat γ 0 0 + mat σ 1 1 * mat γ 1 0) * mat σ 1 1 -
      (mat σ 1 0 * mat γ 0 1 + mat σ 1 1 * mat γ 1 1) * mat σ 1 0 := by
    rw [mat_mul', mat_mul', hinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hP11 : mat (σ * γ * σ⁻¹) 1 1 = -((mat σ 1 0 * mat γ 0 0 + mat σ 1 1 * mat γ 1 0) * mat σ 0 1) +
      (mat σ 1 0 * mat γ 0 1 + mat σ 1 1 * mat γ 1 1) * mat σ 0 0 := by
    rw [mat_mul', mat_mul', hinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hP00, hP10, hP11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
  · linear_combination ((mat σ 0 0 : ℤ) : ZMod N) * ((mat σ 1 1 : ℤ) : ZMod N) * g00 + eN + ((mat σ 0 1 : ℤ) : ZMod N) * ((mat σ 1 1 : ℤ) : ZMod N) * g10 + (((mat σ 0 1 : ℤ) : ZMod N) - ((mat σ 0 0 : ℤ) : ZMod N) * ((mat γ 0 1 : ℤ) : ZMod N) - ((mat σ 0 1 : ℤ) : ZMod N) * ((mat γ 1 1 : ℤ) : ZMod N)) * hs10N
  · linear_combination ((mat σ 1 1 : ℤ) : ZMod N) * ((mat σ 0 0 : ℤ) : ZMod N) * g11 + eN - ((mat σ 1 1 : ℤ) : ZMod N) * ((mat σ 0 1 : ℤ) : ZMod N) * g10 + (((mat σ 0 1 : ℤ) : ZMod N) - ((mat γ 0 0 : ℤ) : ZMod N) * ((mat σ 0 1 : ℤ) : ZMod N) + ((mat γ 0 1 : ℤ) : ZMod N) * ((mat σ 0 0 : ℤ) : ZMod N)) * hs10N
  · linear_combination (((mat γ 0 0 : ℤ) : ZMod N) * ((mat σ 1 1 : ℤ) : ZMod N) - ((mat σ 1 0 : ℤ) : ZMod N) * ((mat γ 0 1 : ℤ) : ZMod N) - ((mat σ 1 1 : ℤ) : ZMod N) * ((mat γ 1 1 : ℤ) : ZMod N)) * hs10N + ((mat σ 1 1 : ℤ) : ZMod N) * ((mat σ 1 1 : ℤ) : ZMod N) * g10
  · linear_combination (((mat γ 0 0 : ℤ) : ZMod l) * ((mat σ 1 1 : ℤ) : ZMod l) - ((mat σ 1 0 : ℤ) : ZMod l) * ((mat γ 0 1 : ℤ) : ZMod l) - ((mat σ 1 1 : ℤ) : ZMod l) * ((mat γ 1 1 : ℤ) : ZMod l)) * hs10l + ((mat σ 1 1 : ℤ) : ZMod l) * ((mat σ 1 1 : ℤ) : ZMod l) * g10l
end GlobalTheory.HeckeFamilyMatrices.CosetReps
