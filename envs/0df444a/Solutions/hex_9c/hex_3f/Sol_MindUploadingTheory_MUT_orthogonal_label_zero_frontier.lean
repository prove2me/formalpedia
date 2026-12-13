-- Prove2me | solution 1 for MindUploadingTheory.MUT_orthogonal_label_zero_frontier
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:02:04.736889+00:00
-- url     : https://prove2.me/submissions/ddad9244-0d4c-4048-ac4f-a4bb3f9e3594

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
import Mathlib.Data.Fintype.BigOperators

open MindUploadingTheory
open scoped BigOperators Matrix ComplexOrder
set_option maxHeartbeats 500000

private theorem p2m_branch_trace_nonneg {I R : Type} [Fintype I] [Fintype R]
    [DecidableEq I] (N : WildeQIT.QChannel I (R × I)) (r : R) (X : Matrix I I ℂ)
    (hX : X.PosSemidef) : 0 ≤ (Matrix.trace (MUT_recordBranch N r X)).re := by
  classical
  let B (k : N.ι) : Matrix I I ℂ := fun a i => N.K k (r,a) i
  have hB : MUT_recordBranch N r X = ∑ k, B k * X * (B k)ᴴ := by
    ext a b
    change (∑ k, N.K k * X * (N.K k)ᴴ) (r,a) (r,b) = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> rfl
  rw [hB, Matrix.trace_sum]
  change 0 ≤ Complex.reAddGroupHom (∑ k, Matrix.trace (B k * X * (B k)ᴴ))
  rw [map_sum]
  exact Finset.sum_nonneg (fun k _ => ((Complex.nonneg_iff.mp
    (hX.mul_mul_conjTranspose_same (B k)).trace_nonneg).1))

theorem solution {I S Q : Type}
    [Fintype I] [Fintype S] [Fintype Q] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] [Nonempty Q]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (_hn : ∑ s, p s = 1)
    (rho : S → Matrix I I ℂ) (hrho : ∀ s, WildeQIT.IsDensityOperator (rho s))
    (P : S → Matrix I I ℂ)
    (hP : ∀ s, (P s).IsHermitian ∧ P s * P s = P s)
    (horth : ∀ s t, s ≠ t → P s * P t = 0)
    (hsum : ∑ s, P s = 1)
    (hsupport : ∀ s, P s * rho s * P s = rho s)
    (M : Q → Matrix I I ℂ) :
    MUT_acquisitionValue p rho (fun s r => if s = r then 0 else 1) M 0 = 0 := by
  classical
  let K (s : S) : Matrix (S × I) I ℂ := fun ra i =>
    if s = ra.1 then P s ra.2 i else 0
  have hstar (s : S) (i j : I) : star (P s j i) = P s i j :=
    congrArg (fun A : Matrix I I ℂ => A i j) (hP s).1.eq
  have hK (s : S) : (K s)ᴴ * K s = P s := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ t : S, if s = t then (P s * P s) i j else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [Matrix.conjTranspose_apply]
        by_cases h : s = t
        · simp only [if_pos h, K, Matrix.mul_apply, hstar]
        · simp [K, h]
      _ = _ := by simp [(hP s).2]
  let N : WildeQIT.QChannel I (S × I) :=
    { ι := S
      K := K
      complete := by simp_rw [hK]; exact hsum }
  have hb (r s : S) : MUT_recordBranch N r (rho s) =
      if s = r then rho s else 0 := by
    ext a b
    change (∑ t : S, K t * rho s * (K t)ᴴ) (r,a) (r,b) = _
    rw [Matrix.sum_apply]
    have hentry (t : S) : (K t * rho s * (K t)ᴴ) (r,a) (r,b) =
        if t = r then (P r * rho s * P r) a b else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      by_cases h : t = r <;> simp [K, h, hstar]
    simp_rw [hentry]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : s = r
    · subst r
      simpa [hsupport]
    · have hz : P r * rho s = 0 := by
        calc
          _ = P r * (P s * rho s * P s) := congrArg (fun A => P r * A) (hsupport s).symm
          _ = (P r * P s) * rho s * P s := by simp only [Matrix.mul_assoc]
          _ = 0 := by simp [horth r s (Ne.symm h)]
      simp [h, hz]
  have hadm : MUT_recordAdmissible rho M 0 N := by
    intro s q
    unfold MUT_recordOutput
    simp_rw [hb]
    simp [MUT_expectation]
  have hvalue : MUT_recordRisk p rho (fun s r => if s = r then 0 else 1) N = 0 := by
    unfold MUT_recordRisk
    simp_rw [hb]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : s = r <;> simp [h]
  let v : Set ℝ := {w | ∃ C : WildeQIT.QChannel I (S × I),
      MUT_recordAdmissible rho M 0 C ∧
        w = MUT_recordRisk p rho (fun s r => if s = r then 0 else 1) C}
  have hmem : 0 ∈ v := ⟨N, hadm, hvalue.symm⟩
  have hlow : ∀ w ∈ v, 0 ≤ w := by
    rintro w ⟨C, _, rfl⟩
    apply Finset.sum_nonneg
    intro s _
    apply Finset.sum_nonneg
    intro r _
    have ht := p2m_branch_trace_nonneg C r (rho s) (hrho s).1
    by_cases h : s = r
    · simp [h]
    · simpa [h] using mul_nonneg (hp s) ht
  exact le_antisymm (csInf_le ⟨0, hlow⟩ hmem) (le_csInf ⟨0, hmem⟩ hlow)
