-- Prove2me | solution 1 for MindUploadingTheory.MUT_approximate_classical_task_closure
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T08:44:59.648873+00:00
-- url     : https://prove2.me/submissions/409feec4-2d55-4a81-8222-f2600b30e275

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Order
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open MindUploadingTheory

namespace P2MQcc

lemma tn_diag {I : Type} [Fintype I] [DecidableEq I] (z : I → ℂ) :
    WildeQIT.traceNorm (Matrix.diagonal z) = ∑ i, ‖z i‖ := by
  unfold WildeQIT.traceNorm
  have h : CFC.sqrt ((Matrix.diagonal z)ᴴ * Matrix.diagonal z) =
      Matrix.diagonal (fun i => ((‖z i‖ : ℝ) : ℂ)) := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      have := Complex.conj_mul' (z i)
      simp only [Pi.star_apply, RCLike.star_def]
      rw [this]
      push_cast
      ring
    · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast norm_nonneg (z i)
  rw [h, Matrix.trace_diagonal]
  simp


def kk {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I) (i j : I) : ℝ :=
  ∑ l, Complex.normSq (N.K l j i)

lemma kk_nonneg {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I) (i j : I) :
    0 ≤ kk N i j :=
  Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)

lemma kk_sum {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I) (i : I) :
    ∑ j, kk N i j = 1 := by
  have h := congrFun (congrFun N.complete i) i
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, kk N i j : ℝ) : ℂ) = 1 := by
    rw [← h]
    unfold kk
    push_cast
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  exact_mod_cast h2

lemma apply_diag {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (d : I → ℂ) (j : I) :
    (N.apply (Matrix.diagonal d)) j j = ∑ i, d i * (kk N i j : ℂ) := by
  unfold WildeQIT.QChannel.apply kk
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have e : (∑ j_1, N.K l j j_1 * Matrix.diagonal d j_1 i) = N.K l j i * d i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [e, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring


lemma kernel_eq {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I) (i j : I) :
    MUT_classicalKernel N i j = kk N i j := by
  unfold MUT_classicalKernel
  have h : (Matrix.single i i (1:ℂ)) = Matrix.diagonal (Pi.single i (1:ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i
      · subst ha; simp [Matrix.single_apply]
      · have ha' : ¬ i = a := fun h => ha h.symm
        simp [Matrix.single_apply, ha, ha']
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hab (h1.symm.trans h2)
  rw [h, apply_diag]
  simp [Pi.single_apply]

lemma apply_psd {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) : (N.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ (fun l _ => hX.mul_mul_conjTranspose_same (N.K l))

lemma apply_trace {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (X : Matrix I I ℂ) : (N.apply X).trace = X.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ l, (N.K l * X * (N.K l)ᴴ).trace = ((N.K l)ᴴ * N.K l * X).trace := by
    intro l
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul]

lemma run_density {I : Type} [Fintype I] [DecidableEq I] (N : ℕ → WildeQIT.QChannel I I)
    (rho : Matrix I I ℂ) (hrho : WildeQIT.IsDensityOperator rho) (t : ℕ) :
    WildeQIT.IsDensityOperator (MUT_quantumRun N rho t) := by
  induction t with
  | zero => exact hrho
  | succ t ih =>
    exact ⟨apply_psd (N t) ih.1, by
      show ((N t).apply (MUT_quantumRun N rho t)).trace = 1
      rw [apply_trace]; exact ih.2⟩

lemma dephase_sub {I : Type} [Fintype I] [DecidableEq I] (X Y : Matrix I I ℂ) :
    MUT_dephase X - MUT_dephase Y = Matrix.diagonal (fun j => X j j - Y j j) := by
  unfold MUT_dephase
  rw [← Matrix.diagonal_sub]

lemma step_bound {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (rho : Matrix I I ℂ) (hrho : WildeQIT.IsDensityOperator rho) (c : I → ℝ) (delta : ℝ)
    (hdef : ∀ sigma : Matrix I I ℂ, WildeQIT.IsDensityOperator sigma →
      WildeQIT.traceNorm (MUT_dephase (N.apply sigma) -
        MUT_dephase (N.apply (MUT_dephase sigma))) ≤ delta) :
    ∑ j, ‖(N.apply rho) j j - (MUT_classicalStep N c j : ℂ)‖ ≤
      delta + ∑ i, ‖rho i i - (c i : ℂ)‖ := by
  have hd := hdef rho hrho
  rw [dephase_sub, tn_diag] at hd
  have key : ∀ j, ‖(N.apply rho) j j - (MUT_classicalStep N c j : ℂ)‖ ≤
      ‖(N.apply rho) j j - (N.apply (MUT_dephase rho)) j j‖ +
        ∑ i, ‖rho i i - (c i : ℂ)‖ * kk N i j := by
    intro j
    have e1 : (N.apply (MUT_dephase rho)) j j = ∑ i, rho i i * (kk N i j : ℂ) := by
      unfold MUT_dephase; rw [apply_diag]
    have e2 : (MUT_classicalStep N c j : ℂ) = ∑ i, (c i : ℂ) * (kk N i j : ℂ) := by
      unfold MUT_classicalStep
      push_cast
      simp_rw [kernel_eq]
    have e3 : (N.apply rho) j j - (MUT_classicalStep N c j : ℂ) =
        ((N.apply rho) j j - (N.apply (MUT_dephase rho)) j j) +
          ∑ i, (rho i i - (c i : ℂ)) * (kk N i j : ℂ) := by
      rw [e2]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← e1]; ring
    rw [e3]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kk_nonneg N i j)]
  calc ∑ j, ‖(N.apply rho) j j - (MUT_classicalStep N c j : ℂ)‖
      ≤ ∑ j, (‖(N.apply rho) j j - (N.apply (MUT_dephase rho)) j j‖ +
          ∑ i, ‖rho i i - (c i : ℂ)‖ * kk N i j) := Finset.sum_le_sum (fun j _ => key j)
    _ = (∑ j, ‖(N.apply rho) j j - (N.apply (MUT_dephase rho)) j j‖) +
          ∑ i, ‖rho i i - (c i : ℂ)‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, kk_sum, mul_one]
    _ ≤ delta + ∑ i, ‖rho i i - (c i : ℂ)‖ := by linarith


lemma run_bound {I : Type} [Fintype I] [DecidableEq I] (N : ℕ → WildeQIT.QChannel I I)
    (rho : Matrix I I ℂ) (hrho : WildeQIT.IsDensityOperator rho) (n : ℕ) (delta : ℕ → ℝ)
    (hdefect : ∀ t < n, ∀ sigma : Matrix I I ℂ,
      WildeQIT.IsDensityOperator sigma →
      WildeQIT.traceNorm (MUT_dephase ((N t).apply sigma) -
        MUT_dephase ((N t).apply (MUT_dephase sigma))) ≤ delta t) :
    ∀ t, t ≤ n → ∑ i, ‖(MUT_quantumRun N rho t) i i -
      (MUT_classicalRun N (MUT_populations rho) t i : ℂ)‖ ≤ ∑ s ∈ Finset.range t, delta s := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    have hh := hrho.1.1.apply i i
    have h2 : (starRingEnd ℂ) (rho i i) = rho i i := hh
    have h3 := Complex.conj_eq_iff_re.mp h2
    show ‖rho i i - ((rho i i).re : ℂ)‖ = 0
    rw [h3]; simp
  | succ t ih =>
    intro ht
    have ht' : t < n := ht
    have h1 := step_bound (N t) (MUT_quantumRun N rho t) (run_density N rho hrho t)
      (MUT_classicalRun N (MUT_populations rho) t) (delta t) (hdefect t ht')
    have h2 := ih ht'.le
    rw [Finset.sum_range_succ]
    show ∑ j, ‖((N t).apply (MUT_quantumRun N rho t)) j j -
      (MUT_classicalStep (N t) (MUT_classicalRun N (MUT_populations rho) t) j : ℂ)‖ ≤ _
    linarith

end P2MQcc

open P2MQcc in
theorem solution {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (N : ℕ → WildeQIT.QChannel I I) (rho : Matrix I I ℂ)
    (hrho : WildeQIT.IsDensityOperator rho) (n : ℕ) (delta : ℕ → ℝ)
    (hdelta : ∀ t < n, 0 ≤ delta t)
    (hdefect : ∀ t < n, ∀ sigma : Matrix I I ℂ,
      WildeQIT.IsDensityOperator sigma →
      WildeQIT.traceNorm (MUT_dephase ((N t).apply sigma) -
        MUT_dephase ((N t).apply (MUT_dephase sigma))) ≤ delta t) :
    WildeQIT.traceNorm (MUT_dephase (MUT_quantumRun N rho n) -
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) n)) ≤
        ∑ t ∈ Finset.range n, delta t
    ∧ (∀ m : I → ℝ, (∀ i, |m i| ≤ 1) →
      |(∑ i, m i * MUT_populations (MUT_quantumRun N rho n) i) -
        (∑ i, m i * MUT_classicalRun N (MUT_populations rho) n i)| ≤
          ∑ t ∈ Finset.range n, delta t) := by
  have hb := run_bound N rho hrho n delta hdefect n le_rfl
  have hdiag : MUT_dephase (MUT_quantumRun N rho n) -
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) n) =
      Matrix.diagonal (fun i => (MUT_quantumRun N rho n) i i -
        (MUT_classicalRun N (MUT_populations rho) n i : ℂ)) := by
    unfold MUT_dephase MUT_diagonalLaw
    rw [← Matrix.diagonal_sub]
  refine ⟨?_, ?_⟩
  · rw [hdiag, tn_diag]; exact hb
  · intro m hm
    refine le_trans ?_ hb
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [← mul_sub, abs_mul]
    have h1 : MUT_populations (MUT_quantumRun N rho n) i -
        MUT_classicalRun N (MUT_populations rho) n i =
        ((MUT_quantumRun N rho n) i i - (MUT_classicalRun N (MUT_populations rho) n i : ℂ)).re := by
      unfold MUT_populations; simp
    rw [h1]
    calc |m i| * |((MUT_quantumRun N rho n) i i -
          (MUT_classicalRun N (MUT_populations rho) n i : ℂ)).re|
        ≤ 1 * ‖(MUT_quantumRun N rho n) i i -
          (MUT_classicalRun N (MUT_populations rho) n i : ℂ)‖ :=
          mul_le_mul (hm i) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
