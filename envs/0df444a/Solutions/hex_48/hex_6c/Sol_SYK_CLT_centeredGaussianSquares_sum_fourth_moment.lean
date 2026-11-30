-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquares_sum_fourth_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:26.488887+00:00
-- url     : https://prove2.me/submissions/c8611201-b59c-443e-a5c7-d3b3bee4faa4

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
public import Theorems.hex_26.hex_22.Thm_SYK_CLT_centeredGaussianSquare_eval_memLp_four
public import Theorems.hex_3b.hex_89.Thm_SYK_CLT_centeredGaussianSquare_fourth_moment
public import Theorems.hex_8d.hex_ca.Thm_SYK_CLT_centeredGaussianSquare_mean
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_97.hex_9e.Thm_SYK_CLT_centeredGaussianSquare_second_moment
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
public import Theorems.hex_d7.hex_d9.Thm_SYK_Probability_fourth_moment_add_of_indep
public import Theorems.hex_40.hex_4c.Thm_SYK_Probability_second_moment_add_of_indep
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK.CLT
section GaussianSums
variable {ι : Type*} [Fintype ι]
private theorem centeredSquareSum_memLp_four (s : Finset ι) :
    MemLp (centeredSquareSum s) 4 (gaussianCouplings ι) := by
  classical
  apply memLp_finsetSum s
  intro i _
  exact centeredGaussianSquare_eval_memLp_four i
private theorem centeredSquareCoordinate_mean (i : ι) :
    (∫ g : ι → ℝ, centeredGaussianSquare (g i) ∂gaussianCouplings ι) = 0 := by
  have h := integral_comp_eval
    (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := centeredGaussianSquare) (by fun_prop)
  simpa [gaussianCouplings, centeredGaussianSquare_mean] using h
private theorem centeredSquareCoordinate_second (i : ι) :
    (∫ g : ι → ℝ, centeredGaussianSquare (g i) ^ 2
      ∂gaussianCouplings ι) = 1 := by
  have h := integral_comp_eval
    (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => centeredGaussianSquare x ^ 2) (by fun_prop)
  simpa [gaussianCouplings, centeredGaussianSquare_second_moment] using h
private theorem centeredSquareCoordinate_fourth (i : ι) :
    (∫ g : ι → ℝ, centeredGaussianSquare (g i) ^ 4
      ∂gaussianCouplings ι) = 15 := by
  have h := integral_comp_eval
    (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => centeredGaussianSquare x ^ 4) (by fun_prop)
  simpa [gaussianCouplings, centeredGaussianSquare_fourth_moment] using h
private theorem centeredSquareSum_mean (s : Finset ι) :
    (∫ g, centeredSquareSum s g ∂gaussianCouplings ι) = 0 := by
  classical
  have hi : ∀ i ∈ s, Integrable
      (fun g : ι → ℝ => centeredGaussianSquare (g i)) (gaussianCouplings ι) := by
    intro i _
    exact (centeredGaussianSquare_eval_memLp_four i).integrable (by norm_num)
  have h := integral_finsetSum (s := s)
    (f := fun i (g : ι → ℝ) => centeredGaussianSquare (g i)) hi
  simp_rw [centeredSquareCoordinate_mean] at h
  simpa [centeredSquareSum] using h
private theorem centeredSquareSum_indep (s : Finset ι) {i : ι} (hi : i ∉ s) :
    IndepFun (centeredSquareSum s)
      (fun g : ι → ℝ => centeredGaussianSquare (g i))
      (gaussianCouplings ι) := by
  let X : ι → (ι → ℝ) → ℝ := fun j g => centeredGaussianSquare (g j)
  have hindep : iIndepFun X (gaussianCouplings ι) := by
    change iIndepFun X (Measure.pi fun _ : ι => gaussianReal 0 1)
    exact iIndepFun_pi (fun _ => centeredGaussianSquare_measurable.aemeasurable)
  have hmeas (j : ι) : Measurable (X j) := by
    dsimp [X]
    fun_prop
  have h := hindep.indepFun_finsetSum_of_notMem hmeas hi
  have heq : (∑ j ∈ s, X j) = centeredSquareSum s := by
    funext g
    simp [X, centeredSquareSum, Finset.sum_apply]
  rw [heq] at h
  exact h
private theorem centeredSquareSum_second (s : Finset ι) :
    (∫ g, centeredSquareSum s g ^ 2 ∂gaussianCouplings ι) =
      (s.card : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [centeredSquareSum]
  | @insert i s hi ih =>
      have hadd := SYK.Probability.second_moment_add_of_indep
        (centeredSquareSum_memLp_four s)
        (centeredGaussianSquare_eval_memLp_four i)
        (centeredSquareSum_indep s hi)
        (centeredSquareSum_mean s)
        (centeredSquareCoordinate_mean i)
      calc
        (∫ g, centeredSquareSum (insert i s) g ^ 2
          ∂gaussianCouplings ι) =
            ∫ g, (centeredSquareSum s g + centeredGaussianSquare (g i)) ^ 2
              ∂gaussianCouplings ι := by
                congr 1
                funext g
                simp [centeredSquareSum, Finset.sum_insert hi, add_comm]
        _ = (s.card : ℝ) + 1 := by
          rw [hadd, ih, centeredSquareCoordinate_second]
        _ = ((insert i s).card : ℝ) := by
          simp [Finset.card_insert_of_notMem hi]
private theorem centeredSquareSum_fourth (s : Finset ι) :
    (∫ g, centeredSquareSum s g ^ 4 ∂gaussianCouplings ι) =
      3 * (s.card : ℝ) ^ 2 + 12 * (s.card : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [centeredSquareSum]
  | @insert i s hi ih =>
      have hadd := SYK.Probability.fourth_moment_add_of_indep
        (centeredSquareSum_memLp_four s)
        (centeredGaussianSquare_eval_memLp_four i)
        (centeredSquareSum_indep s hi)
        (centeredSquareSum_mean s)
        (centeredSquareCoordinate_mean i)
      calc
        (∫ g, centeredSquareSum (insert i s) g ^ 4
          ∂gaussianCouplings ι) =
            ∫ g, (centeredSquareSum s g + centeredGaussianSquare (g i)) ^ 4
              ∂gaussianCouplings ι := by
                congr 1
                funext g
                simp [centeredSquareSum, Finset.sum_insert hi, add_comm]
        _ = 3 * (s.card : ℝ) ^ 2 + 12 * (s.card : ℝ) +
            6 * (s.card : ℝ) + 15 := by
          rw [hadd, ih, centeredSquareSum_second,
            centeredSquareCoordinate_second, centeredSquareCoordinate_fourth]
          ring
        _ = 3 * ((insert i s).card : ℝ) ^ 2 +
            12 * ((insert i s).card : ℝ) := by
          rw [Finset.card_insert_of_notMem hi]
          push_cast
          ring
end GaussianSums
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
variable {ι : Type*} [Fintype ι]
namespace SYK.CLT
theorem _root_.solution :
    (∫ g : ι → ℝ,
      (∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) =
      3 * (Fintype.card ι : ℝ) ^ 2 + 12 * (Fintype.card ι : ℝ) := by
  simpa [centeredSquareSum] using
    centeredSquareSum_fourth (ι := ι) (Finset.univ : Finset ι)
end SYK.CLT
