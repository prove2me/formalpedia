-- Prove2me | solution 1 for SharpQMix.one_sided_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:17.38729+00:00
-- url     : https://prove2.me/submissions/d8a428ab-bea1-4364-8b8a-01a99ec8f122

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option linter.unusedSimpArgs false

open Matrix
open scoped ComplexOrder MatrixOrder

open SharpQMix

namespace SQMOneSided

/-- `diagonal` as a star-algebra homomorphism. -/
noncomputable def diagStarAlgHom (n : Type) [Fintype n] [DecidableEq n] :
    (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ where
  toAlgHom := Matrix.diagonalAlgHom ℂ
  map_star' x := by
    show Matrix.diagonal (star x) = star (Matrix.diagonal x)
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- Functional calculus of a real diagonal matrix (the argument of the platform theorem
`QEC.Semantics.FiniteMatrixEntropy.cfc_diagonal`). -/
lemma cfc_diag {n : Type} [Fintype n] [DecidableEq n] (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) = Matrix.diagonal fun i => (f (d i) : ℂ) := by
  let _ : ContinuousFunctionalCalculus ℂ (n → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℝ (n → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℂ ℂ IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℝ ℂ IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let a : n → ℂ := fun i => (d i : ℂ)
  let phi : (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ := diagStarAlgHom n
  have hphi : Continuous phi := by
    change Continuous (fun x : n → ℂ => Matrix.diagonal x)
    exact continuous_id.matrix_diagonal
  have ha : IsSelfAdjoint a := by
    change star a = a
    ext i
    simp [a]
  have hphia : IsSelfAdjoint (phi a) := by
    dsimp [phi, diagStarAlgHom, a]
    change (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (by simp)
  have hspectrum : (spectrum ℝ a).Finite := by
    rw [Pi.spectrum_eq]
    apply Set.finite_iUnion
    intro i
    refine (Set.finite_singleton (d i)).subset ?_
    intro x hx
    have hx' := CFC.spectrum_algebraMap_subset (A := ℂ) (d i) hx
    simpa [a] using hx'
  have hcontinuity : ContinuousOn f (spectrum ℝ a) := hspectrum.continuousOn f
  have hunion : (⋃ i, spectrum ℝ (a i)).Finite := by
    rw [← Pi.spectrum_eq]
    exact hspectrum
  have hmap := phi.map_cfc f a hcontinuity hphi ha hphia
  calc
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) = phi (cfc f a) := by
      simpa [phi, diagStarAlgHom, a] using hmap.symm
    _ = phi (fun i => cfc f (a i)) := by
      rw [cfc_map_pi (R := ℝ) (S := ℂ) (A := fun _ : n => ℂ)
        (p := IsSelfAdjoint) (q := fun _ => IsSelfAdjoint) f a
        (hf := hunion.continuousOn f) (ha := ha) (ha' := by
        intro i
        change IsSelfAdjoint (a i)
        exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (by simp [a]))]
    _ = Matrix.diagonal fun i => (f (d i) : ℂ) := by
      change Matrix.diagonal (fun i => cfc f (a i)) = _
      congr 1
      funext i
      simpa [a] using (cfc_algebraMap (p := IsSelfAdjoint) (A := ℂ) (R := ℝ) (d i) f)

lemma sqrt34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

lemma sqrt14 : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 2)]

lemma hA : Aeps (1 / 2) = Matrix.of ![![((3 / 8 : ℝ) : ℂ), ((Real.sqrt 3 / 8 : ℝ) : ℂ)],
    ![((Real.sqrt 3 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)]] := by
  have hs : sEps (1 / 2) = 1 / 2 := by unfold sEps; norm_num
  have e1 : (1 : ℝ) - 1 / 2 / 2 = 3 / 4 := by norm_num
  have e2 : (1 : ℝ) / 2 / 2 = 1 / 4 := by norm_num
  have e3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e4 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Aeps, BepsSqrt, veps, hs, e1, e2, e3, e4, sqrt34, sqrt14, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, if_true, if_false, mul_zero, zero_mul,
      add_zero, zero_add, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ite_true, ite_false,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    · norm_cast
      rw [h12]
      first
        | ring1
        | linear_combination (1 / 8 : ℝ) * h3

lemma hB : Beps (1 / 2) = Matrix.diagonal (fun i => ((![(3 / 4 : ℝ), 1 / 4] i : ℝ) : ℂ)) := by
  unfold Beps
  congr 1
  funext i
  fin_cases i <;> norm_num

lemma hL : matLog (Beps (1 / 2)) =
    Matrix.diagonal (fun i => ((Real.log (![(3 / 4 : ℝ), 1 / 4] i) : ℝ) : ℂ)) := by
  rw [matLog, hB, cfc_diag]

lemma hlog : Real.log (3 / 4) - Real.log (1 / 4) = Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

lemma comm_generic (a b c d l0 l1 : ℂ) :
    SharpQMix.comm (Matrix.of ![![a, b], ![c, d]]) (Matrix.diagonal ![l0, l1]) =
      Matrix.of ![![0, b * (l1 - l0)], ![c * (l0 - l1), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SharpQMix.comm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.vecMul_diagonal] <;> ring

lemma hL' : matLog (Beps (1 / 2)) =
    Matrix.diagonal ![((Real.log (3 / 4) : ℝ) : ℂ), ((Real.log (1 / 4) : ℝ) : ℂ)] := by
  rw [hL]; congr 1; funext i; fin_cases i <;> rfl

/-- The commutator, explicitly. -/
lemma hC : SharpQMix.comm (Aeps (1 / 2)) (matLog (Beps (1 / 2))) =
    Matrix.of ![![0, -((Real.sqrt 3 / 8 * Real.log 3 : ℝ) : ℂ)],
      ![((Real.sqrt 3 / 8 * Real.log 3 : ℝ) : ℂ), 0]] := by
  rw [hA, hL', comm_generic]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · show ((Real.sqrt 3 / 8 : ℝ) : ℂ) * (((Real.log (1 / 4) : ℝ) : ℂ) - ((Real.log (3 / 4) : ℝ) : ℂ)) =
      -(((Real.sqrt 3 / 8 * Real.log 3) : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    linear_combination (-(Real.sqrt 3 / 8)) * hlog
  · show ((Real.sqrt 3 / 8 : ℝ) : ℂ) * (((Real.log (3 / 4) : ℝ) : ℂ) - ((Real.log (1 / 4) : ℝ) : ℂ)) =
      (((Real.sqrt 3 / 8 * Real.log 3) : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    linear_combination (Real.sqrt 3 / 8) * hlog
  · rfl

lemma CC_generic (r : ℝ) :
    (Matrix.of ![![0, -(r : ℂ)], ![(r : ℂ), 0]])ᴴ * Matrix.of ![![0, -(r : ℂ)], ![(r : ℂ), 0]] =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.conj_ofReal]
  all_goals ring

lemma trace_sqrt_generic (r : ℝ) (hr0 : 0 ≤ r) :
    (Matrix.trace (CFC.sqrt (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).re = 2 * r := by
  have hsq : CFC.sqrt (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply CFC.sqrt_unique
    · rw [smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul, sq]
    · rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast hr0)
  rw [hsq, Matrix.trace_smul, Matrix.trace_one]
  simp [Fintype.card_fin]
  ring

lemma traceNorm_val : WildeQIT.traceNorm (SharpQMix.comm (Aeps (1 / 2)) (matLog (Beps (1 / 2)))) =
    Real.sqrt 3 / 4 * Real.log 3 := by
  have hr0 : 0 ≤ Real.sqrt 3 / 8 * Real.log 3 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    positivity
  unfold WildeQIT.traceNorm
  rw [hC, CC_generic, trace_sqrt_generic _ hr0]
  ring

lemma hA_rank1 : Aeps (1 / 2) = Matrix.vecMulVec
    ![((Real.sqrt 3 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ), ((1 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ)]
    (star ![((Real.sqrt 3 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ),
      ((1 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ)]) := by
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    · norm_cast
      first
        | linear_combination (-(Real.sqrt 3 / 4)) * h12
        | linear_combination (Real.sqrt 3 / 4) * h12
        | nlinarith [h12, h3]

lemma hBA_rank1 : Beps (1 / 2) - Aeps (1 / 2) = Matrix.vecMulVec
    ![((Real.sqrt 3 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ), ((-(1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ)]
    (star ![((Real.sqrt 3 / 2 * Real.sqrt (1 / 2) : ℝ) : ℂ),
      ((-(1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ)]) := by
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hA, hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.sub_apply, Matrix.diagonal_apply, if_true, if_false, Fin.one_eq_zero_iff,
      one_ne_zero, zero_ne_one, OfNat.ofNat_ne_zero, ite_true, ite_false] <;>
    · norm_cast
      first
        | linear_combination (-(Real.sqrt 3 / 4)) * h12
        | linear_combination (Real.sqrt 3 / 4) * h12
        | nlinarith [h12, h3]

lemma numeric : 1 / 2 * Real.log 2 < Real.sqrt 3 / 4 * Real.log 3 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hs3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

end SQMOneSided

open SQMOneSided in
/-- **One-sided estimate counterexample** (arXiv:2609.39814v1, p. 3). For `ε = 1/2` the family (17)
gives `‖[A_{1/2}, log B_{1/2}]‖₁ = (√3/4) log 3 > (1/2) log 2`; hence the one-sided estimate
`‖[A, log B]‖₁ ≤ p log(1/p)` (`c = 1`) fails for some admissible pair `0 ≤ A ≤ B`, `Tr B = 1`,
`p = Tr A`. -/
theorem solution :
    WildeQIT.traceNorm (comm (Aeps (1 / 2)) (matLog (Beps (1 / 2)))) =
        Real.sqrt 3 / 4 * Real.log 3 ∧
      1 / 2 * Real.log 2 < Real.sqrt 3 / 4 * Real.log 3 ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ (B - A).PosSemidef ∧ B.trace = 1 ∧
        A.trace.re * Real.log (1 / A.trace.re) < WildeQIT.traceNorm (comm A (matLog B)) := by
  refine ⟨traceNorm_val, numeric, Aeps (1 / 2), Beps (1 / 2), ?_, ?_, ?_, ?_⟩
  · rw [hA_rank1]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [hBA_rank1]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [hB]
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  · have htrA : (Aeps (1 / 2)).trace.re = 1 / 2 := by
      rw [hA]
      simp [Matrix.trace, Fin.sum_univ_two]
      norm_num
    rw [htrA, traceNorm_val]
    have : Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
    rw [this]
    exact numeric
