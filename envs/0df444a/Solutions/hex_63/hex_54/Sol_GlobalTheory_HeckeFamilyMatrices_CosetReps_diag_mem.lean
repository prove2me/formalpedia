-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.diag_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:28.024806+00:00
-- url     : https://prove2.me/submissions/5a2b7b93-d51c-4fe8-aaf0-82ca3d5444db

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_slMk_mem_lev
import Theorems.hex_4b.hex_6e.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_exists_upper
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
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) (hqNl : ¬ q ∣ N * l) (hqN : IsUnit (q : ZMod N))
    (σ : SL(2, ℤ)) (hσ : IsDiam N l (q : ZMod N) σ) :
    ∃ γ₁ γ₂ : Lev N l, mat σ * dg q 1 = mat γ₁ * dg 1 q * mat γ₂ := by
  have := Fact.mk hq
  obtain ⟨hs10N, hs10l, hs11, hs00⟩ := diam_facts hσ
  have hσd := sl2_entry_det_eq_one σ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ((N * l : ℕ) : ℤ) := ⟨_, rfl⟩
  have hnN : ((n : ℤ) : ZMod N) = 0 := by rw [hn]; push_cast; simp
  have hnl : ((n : ℤ) : ZMod l) = 0 := by rw [hn]; push_cast; simp
  have hnq : ((n : ℤ) : ZMod q) ≠ 0 := by
    rw [hn, Int.cast_natCast, Ne, CharP.cast_eq_zero_iff (ZMod q) q]
    exact hqNl
  have hqq : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
  have hdetM : (mat σ 0 0 * q + mat σ 0 1 * n) * mat σ 1 1 - mat σ 0 1 * (mat σ 1 0 * q + mat σ 1 1 * n) = q := by
    linear_combination (q : ℤ) * hσd
  have haM : ((mat σ 0 0 * q + mat σ 0 1 * n : ℤ) : ZMod N) = 1 := by
    push_cast
    linear_combination hs00 + ((mat σ 0 1 : ℤ) : ZMod N) * hnN
  have hcM : ((mat σ 1 0 * q + mat σ 1 1 * n : ℤ) : ZMod N) = 0 := by
    push_cast
    linear_combination (q : ZMod N) * hs10N + ((mat σ 1 1 : ℤ) : ZMod N) * hnN
  have hclM : ((mat σ 1 0 * q + mat σ 1 1 * n : ℤ) : ZMod l) = 0 := by
    push_cast
    linear_combination (q : ZMod l) * hs10l + ((mat σ 1 1 : ℤ) : ZMod l) * hnl
  have hndM : ¬ (((mat σ 0 0 * q + mat σ 0 1 * n : ℤ) : ZMod q) = 0 ∧ ((mat σ 1 0 * q + mat σ 1 1 * n : ℤ) : ZMod q) = 0) := by
    rintro ⟨h1, h2⟩
    push_cast at h1 h2
    have h1' : ((mat σ 0 1 : ℤ) : ZMod q) * (n : ZMod q) = 0 := by linear_combination h1 - ((mat σ 0 0 : ℤ) : ZMod q) * hqq
    have h2' : ((mat σ 1 1 : ℤ) : ZMod q) * (n : ZMod q) = 0 := by linear_combination h2 - ((mat σ 1 0 : ℤ) : ZMod q) * hqq
    have hs01 := (mul_eq_zero.1 h1').resolve_right hnq
    have hs11q := (mul_eq_zero.1 h2').resolve_right hnq
    have e := congrArg (Int.cast : ℤ → ZMod q) hσd
    push_cast at e
    exact one_ne_zero (by linear_combination -e + ((mat σ 0 0 : ℤ) : ZMod q) * hs11q - ((mat σ 1 0 : ℤ) : ZMod q) * hs01 : (1 : ZMod q) = 0)
  obtain ⟨j, -, γ, hγ, hM⟩ := exists_upper hq hqN
    !![mat σ 0 0 * q + mat σ 0 1 * n, mat σ 0 1; mat σ 1 0 * q + mat σ 1 1 * n, mat σ 1 1] hdetM haM hcM hclM hndM
  have hdet2 : (1 - (j : ℤ) * n) * 1 - (j : ℤ) * (-n) = 1 := by ring
  refine ⟨⟨γ, hγ⟩, ⟨slMk (1 - (j : ℤ) * n) j (-n) 1 hdet2, slMk_mem_lev hdet2 ?_ (by simp) ?_ ?_⟩, ?_⟩
  · push_cast
    linear_combination -((j : ZMod N)) * hnN
  · push_cast
    linear_combination -hnN
  · push_cast
    linear_combination -hnl
  · have hUV : dg 1 q * mat (slMk (1 - (j : ℤ) * n) j (-n) 1 hdet2) =
        !![1, (j : ℤ); 0, (q : ℤ)] * !![1, 0; -n, 1] := by
      rw [mat_slMk]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    show mat σ * dg q 1 = mat γ * dg 1 q * mat (slMk (1 - (j : ℤ) * n) j (-n) 1 hdet2)
    rw [Matrix.mul_assoc, hUV, ← Matrix.mul_assoc, ← hM]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
end GlobalTheory.HeckeFamilyMatrices.CosetReps
