-- Prove2me | solution 1 for PathCount2k.lemma_2_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:27:42.988134+00:00
-- url     : https://prove2.me/submissions/d9537011-78f0-49d8-b950-d4f5aa121b0b

import Mathlib
import Definitions.hex_31.hex_01.Def_PathCount2k_Graph
import Definitions.hex_90.hex_9a.Def_PathCount2k_Exterior
import Definitions.hex_c4.hex_1f.Def_PathCount2k_Gaussian
import Definitions.hex_49.hex_4f.Def_PathCount2k_Finite

open MeasureTheory ProbabilityTheory

open PathCount2k

namespace P2M_b1e1b000

instance xiLaw_isFinite : IsFiniteMeasure xiLaw := by
  unfold xiLaw; infer_instance

lemma integrable_xi (f : ℝ → ℝ) : Integrable f xiLaw := by
  unfold xiLaw
  refine (((((integrable_dirac ?_).smul_measure_nnreal).add_measure
    ((integrable_dirac ?_).smul_measure_nnreal)).add_measure
    ((integrable_dirac ?_).smul_measure_nnreal)).add_measure
    ((integrable_dirac ?_).smul_measure_nnreal)).add_measure
    ((integrable_dirac ?_).smul_measure_nnreal) <;> simp

lemma integral_xi (f : ℝ → ℝ) : ∫ x, f x ∂xiLaw =
    (1 / 12) * f (-2) + (1 / 6) * f (-1) + (1 / 2) * f 0 + (1 / 6) * f 1 + (1 / 12) * f 2 := by
  have hi : ∀ (c : NNReal) (a : ℝ), Integrable f (c • Measure.dirac a) :=
    fun c a => (integrable_dirac (by simp)).smul_measure_nnreal
  unfold xiLaw
  rw [integral_add_measure ((((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)).add_measure
      (hi _ _)) (hi _ _),
    integral_add_measure (((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)) (hi _ _),
    integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def]
  push_cast
  ring

lemma gauss_mgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = fun t ↦ Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]
  ext t
  simp

lemma hd (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t ↦ p t * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
  ext t
  have h1 : HasDerivAt (fun t ↦ Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    ring
  exact ((hp t).mul h1).deriv.trans (by ring)

lemma gauss_moment_eq_iteratedDeriv (n : ℕ) :
    ∫ x, x ^ n ∂(gaussianReal 0 1) = iteratedDeriv n (fun t ↦ Real.exp (t ^ 2 / 2)) 0 := by
  rw [← gauss_mgf, iteratedDeriv_mgf_zero (by simp)]
  rfl

lemma i0 : iteratedDeriv 0 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (1 : ℝ) * Real.exp (t ^ 2 / 2) := by
  simp

lemma i1 : iteratedDeriv 1 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ t * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i0, hd (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ hasDerivAt_const t 1)]
  ext t; ring

lemma i2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i1, hd (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ hasDerivAt_id' t)]
  ext t; ring

lemma i3 : iteratedDeriv 3 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i2, hd (fun t ↦ 1 + t ^ 2) (fun t ↦ 2 * t)]
  · ext t; ring
  · intro t
    exact ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)

lemma i4 : iteratedDeriv 4 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i3, hd (fun t ↦ 3 * t + t ^ 3) (fun t ↦ 3 + 3 * t ^ 2)]
  · ext t; ring
  · intro t
    have h := ((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)
    have e : (fun t : ℝ => 3 * t + t ^ 3) = (fun y => 3 * y) + fun x => x ^ 3 := rfl
    rw [e]
    exact h.congr_deriv (by norm_num)

lemma moment_eq (n : ℕ) (hn : n ≤ 4) :
    ∫ x, x ^ n ∂(gaussianReal 0 1) = ∫ x, x ^ n ∂xiLaw := by
  rw [gauss_moment_eq_iteratedDeriv, integral_xi]
  interval_cases n
  · rw [i0]; norm_num
  · rw [i1]; norm_num
  · rw [i2]; norm_num
  · rw [i3]; norm_num
  · rw [i4]; norm_num

lemma integrable_gauss_pow (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp) n

end P2M_b1e1b000

open P2M_b1e1b000 in
theorem solution (s : ℕ) (F : MvPolynomial (Fin s) ℝ) (hF : ∀ i, F.degreeOf i ≤ 4) :
    Integrable (fun x => MvPolynomial.eval x F) (Measure.pi fun _ : Fin s => gaussianReal 0 1) ∧
      Integrable (fun x => MvPolynomial.eval x F) (Measure.pi fun _ : Fin s => xiLaw) ∧
      ∫ x, MvPolynomial.eval x F ∂(Measure.pi fun _ : Fin s => gaussianReal 0 1) =
        ∫ x, MvPolynomial.eval x F ∂(Measure.pi fun _ : Fin s => xiLaw) := by
  have hev : (fun x : Fin s → ℝ => MvPolynomial.eval x F) =
      fun x => ∑ d ∈ F.support, F.coeff d * ∏ i, x i ^ d i := by
    funext x
    exact MvPolynomial.eval_eq' x F
  have hintG : ∀ d : Fin s →₀ ℕ, Integrable (fun x : Fin s → ℝ => ∏ i, x i ^ d i)
      (Measure.pi fun _ => gaussianReal 0 1) := fun d =>
    Integrable.fintype_prod (f := fun i (y : ℝ) => y ^ d i) (fun i => integrable_gauss_pow (d i))
  have hintX : ∀ d : Fin s →₀ ℕ, Integrable (fun x : Fin s → ℝ => ∏ i, x i ^ d i)
      (Measure.pi fun _ => xiLaw) := fun d =>
    Integrable.fintype_prod (f := fun i (y : ℝ) => y ^ d i) (fun i => integrable_xi _)
  rw [hev]
  refine ⟨integrable_finsetSum _ (fun d _ => (hintG d).const_mul _),
    integrable_finsetSum _ (fun d _ => (hintX d).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun d _ => (hintG d).const_mul _),
    integral_finsetSum _ (fun d _ => (hintX d).const_mul _)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => y ^ d i),
    integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => y ^ d i)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact moment_eq (d i) (le_trans (MvPolynomial.monomial_le_degreeOf i hd) (hF i))
