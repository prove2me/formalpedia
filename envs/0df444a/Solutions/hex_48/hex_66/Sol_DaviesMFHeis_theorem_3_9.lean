-- Prove2me | solution 1 for DaviesMFHeis.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:39:06.076963+00:00
-- url     : https://prove2.me/submissions/3626f3d4-fbbd-46dd-980a-04aa9c230cf0

import Theorems.hex_47.hex_49.Thm_DaviesMFHeis_lemma_3_3
import Theorems.hex_15.hex_59.Thm_DaviesMFHeis_corollary_D_3
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis


theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *

/-- Distinct Casimir values give orthogonal physical spin projections. -/
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]

end DaviesPort

namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
open scoped ComplexOrder

private theorem spin_nonneg {n : ℕ} (s : spins n) : 0 ≤ (s : ℝ) := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp s.property
  have : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast this
  linarith

theorem spin_proj_mul (n : ℕ) (s t : spins n) :
    Pi n s * Pi n t = if s = t then Pi n s else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x hx
    by_cases he : x = s.val * (s.val + 1) <;> simp [he]
  · rw [if_neg h]
    apply Pi_mul_Pi_of_ne
    intro e
    have hz : (s.val-t.val) * (s.val+t.val+1) = 0 := by nlinarith
    have hp : 0 < s.val+t.val+1 := by linarith [spin_nonneg s, spin_nonneg t]
    exact h (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')))

theorem block_trace_zero {n : ℕ} (t : spins n) (h : (Pi n t).trace = 0) :
    Pi n t = 0 := by
  have hs : Pi n t * Pi n t = Pi n t := by simp [spin_proj_mul n t t]
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hself : (Pi n t).IsHermitian := by
    rw [spinProj_eq_cfc]
    exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
  simpa only [hself.eq, hs] using h

private theorem eigen_of_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) {z : ℂ} {c : ι → ℂ} (hc : c ≠ 0)
    (he : Bᵀ *ᵥ c = z • c) : z ∈ eigsOn B.toLin' ⊤ := by
  have ht : Module.End.HasEigenvalue (Matrix.toLin' Bᵀ) z :=
    Module.End.hasEigenvalue_of_hasEigenvector (f := Matrix.toLin' Bᵀ) (μ := z) ⟨Module.End.mem_eigenspace_iff.mpr he, hc⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_transpose,
    ← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ht
  obtain ⟨y, hy⟩ := ht.exists_hasEigenvector
  exact ⟨y, Submodule.mem_top, hy.2, hy.apply_eq_smul⟩

/-- Every scalar eigenobservable yields an eigenvector of the trace-defined coarse matrix.
The transposition results from the mission's ordering of the two spin arguments. -/
theorem matGap_le_spanGap (β : ℝ) (n : ℕ) :
    matGap (LcgMat β n) ≤ gapOn (Lloc β n) (Submodule.span ℂ (Pi n '' (spins n : Set ℝ))) := by
  classical
  apply sInf_le_sInf
  apply Set.image_mono
  apply Set.sdiff_subset_sdiff_left
  rintro z ⟨X, hX, hne, hL⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).mp hX
  let c : spins n → ℂ := fun s ↦ if Pi n s = 0 then 0 else b s
  have hXc : ∑ s : spins n, c s • Pi n s = X := by
    rw [← hb]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : Pi n s = 0 <;> simp [c,h]
  have hc : c ≠ 0 := by
    intro hz
    exact hne (by rw [← hXc, hz]; simp)
  apply eigen_of_transpose (LcgMat β n) hc
  ext t
  change (∑ s : spins n, Lcg β n s t * c s) = z * c t
  by_cases htrace : (Pi n t).trace = 0
  · have hzero := block_trace_zero t htrace
    simp [Lcg, hzero,c]
  have hdiag : (Pi n t * X).trace = c t * (Pi n t).trace := by
    rw [← hXc, Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, spin_proj_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ h
      simp [Ne.symm h]
    · simp
  have h := congrArg (fun Y ↦ (Pi n t * Y).trace) hL
  change (Pi n t * Lloc β n X).trace = (Pi n t * (z • X)).trace at h
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hdiag] at h
  conv_lhs at h => rw [← hXc, map_sum, Finset.mul_sum, Matrix.trace_sum]
  simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  calc
    _ = (∑ s : spins n, c s * (Pi n t * Lloc β n (Pi n s)).trace) / (Pi n t).trace := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      unfold Lcg
      ring
    _ = _ := by rw [h]; field_simp

theorem transfer_3_9 :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ gapOn (Lloc β n) (Asec n 0)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ gapOn (Lloc 2 n) (Asec n 0)) := by
  have h (β : ℝ) (n : ℕ) (hn : 1 ≤ n) : matGap (LcgMat β n) ≤ gapOn (Lloc β n) (Asec n 0) := by
    rw [← (lemma_3_3 n hn).2.1]
    exact matGap_le_spanGap β n
  constructor
  · intro β hβ hcrit
    obtain ⟨c, hc, hall⟩ := corollary_D_3.1 β hβ hcrit
    exact ⟨c, hc, fun n hn ↦ (hall n hn).trans (h β n hn)⟩
  · obtain ⟨c, hc, hall⟩ := corollary_D_3.2
    exact ⟨c, hc, fun n hn ↦ (hall n hn).trans (h 2 n hn)⟩

end DaviesPort.ScalarSector

open DaviesMFHeis

theorem solution :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ gapOn (Lloc β n) (Asec n 0)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ gapOn (Lloc 2 n) (Asec n 0)) := DaviesPort.ScalarSector.transfer_3_9
