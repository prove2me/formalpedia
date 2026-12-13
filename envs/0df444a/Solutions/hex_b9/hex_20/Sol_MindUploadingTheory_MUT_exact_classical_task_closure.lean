-- Prove2me | solution 1 for MindUploadingTheory.MUT_exact_classical_task_closure
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:28:17.493358+00:00
-- url     : https://prove2.me/submissions/465bf0d9-1e81-4964-81f8-6ef393296ab1

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
open scoped BigOperators Matrix

open ComplexOrder
namespace MindUploadingTheory

lemma mut_apply_psd {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) : (N.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  refine Matrix.posSemidef_sum _ (fun l _ => ?_)
  exact hX.mul_mul_conjTranspose_same _

lemma mut_apply_trace {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (X : Matrix I I ℂ) : (N.apply X).trace = X.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ l, (N.K l * X * (N.K l)ᴴ).trace = ((N.K l)ᴴ * N.K l * X).trace := by
    intro l
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul]

lemma mut_apply_dens {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    {X : Matrix I I ℂ} (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (N.apply X) :=
  ⟨mut_apply_psd N hX.1, by rw [mut_apply_trace]; exact hX.2⟩

lemma mut_apply_add_smul {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (X : Matrix I I ℂ) (c : ℂ) : N.apply (c • X) = c • N.apply X := by
  unfold WildeQIT.QChannel.apply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma mut_apply_sum {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (f : I → Matrix I I ℂ) : N.apply (∑ i, f i) = ∑ i, N.apply (f i) := by
  unfold WildeQIT.QChannel.apply
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

lemma mut_diag_real {I : Type} [Fintype I] [DecidableEq I] (N : WildeQIT.QChannel I I)
    (i j : I) : N.apply (Matrix.single i i (1:ℂ)) j j = ((MUT_classicalKernel N i j : ℝ) : ℂ) := by
  have hp : (Matrix.single i i (1:ℂ)).PosSemidef := by
    have : Matrix.single i i (1:ℂ) = Matrix.vecMulVec (Pi.single i 1) (star (Pi.single i (1:ℂ))) := by
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply, ha, hb, Ne.symm]

    rw [this]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have h := (mut_apply_psd N hp).diag_nonneg (i := j)
  unfold MUT_classicalKernel
  apply Complex.ext
  · simp
  · have := (Complex.nonneg_iff.mp h).2
    simp at this ⊢
    exact this.symm

end MindUploadingTheory

open MindUploadingTheory in
theorem solution {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (N : ℕ → WildeQIT.QChannel I I) (rho : Matrix I I ℂ)
    (hrho : WildeQIT.IsDensityOperator rho) (n : ℕ)
    (hclosed : ∀ t < n, ∀ sigma : Matrix I I ℂ,
      WildeQIT.IsDensityOperator sigma →
      MUT_dephase ((N t).apply sigma) =
        MUT_dephase ((N t).apply (MUT_dephase sigma))) :
    MUT_dephase (MUT_quantumRun N rho n) =
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) n) ∧
    (∀ m : I → ℝ,
      ∑ i, m i * MUT_populations (MUT_quantumRun N rho n) i =
        ∑ i, m i * MUT_classicalRun N (MUT_populations rho) n i) := by
  have dens : ∀ t, WildeQIT.IsDensityOperator (MUT_quantumRun N rho t) := by
    intro t
    induction t with
    | zero => exact hrho
    | succ t ih => exact mut_apply_dens _ ih
  have key : ∀ t ≤ n, MUT_dephase (MUT_quantumRun N rho t) =
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) t) := by
    intro t
    induction t with
    | zero =>
      intro _
      ext a b
      by_cases hab : a = b
      · subst hab
        have h := hrho.1.diag_nonneg (i := a)
        have := (Complex.nonneg_iff.mp h).2
        simp [MUT_dephase, MUT_diagonalLaw, MUT_quantumRun, MUT_classicalRun, MUT_populations]
        apply Complex.ext <;> simp
        exact this.symm
      · simp [MUT_dephase, MUT_diagonalLaw, Matrix.diagonal_apply_ne _ hab]
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      show MUT_dephase ((N t).apply (MUT_quantumRun N rho t)) = _
      rw [hclosed t (by omega) _ (dens t), ih]
      ext a b
      by_cases hab : a = b
      · subst hab
        have : MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) t) =
            ∑ i, ((MUT_classicalRun N (MUT_populations rho) t i : ℝ) : ℂ) • Matrix.single i i (1:ℂ) := by
          ext x y
          simp [MUT_diagonalLaw, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy]; symm; apply Finset.sum_eq_zero; intro c _
            rw [if_neg]; rintro ⟨h1, h2⟩; exact hxy (h1.symm.trans h2)
        rw [this, mut_apply_sum]
        simp only [mut_apply_add_smul, MUT_dephase, MUT_diagonalLaw, MUT_classicalRun,
          MUT_classicalStep, Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
          mut_diag_real]
        push_cast
        simp
      · simp [MUT_dephase, MUT_diagonalLaw, Matrix.diagonal_apply_ne _ hab]
  have h1 := key n le_rfl
  refine ⟨h1, fun m => ?_⟩
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have := congrFun (congrFun h1 i) i
  simpa [MUT_dephase, MUT_diagonalLaw, MUT_populations] using
    congrArg Complex.re this

