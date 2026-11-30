-- Prove2me | solution 1 for SYK.GaussianChaos.integral_hermiteMulti_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:22.066624+00:00
-- url     : https://prove2.me/submissions/9cd2484a-c80f-43d5-9888-8f8e0e7743bb

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Theorems.hex_3a.hex_71.Thm_SYK_GaussianChaos_hermite_coefficient_ibp
public import Theorems.hex_9c.hex_e0.Thm_SYK_GaussianChaos_multiIndexList_length

section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
private theorem partialList_zero (l : List ι) :
    partialList l (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      have hderiv : coordDeriv i (fun _ => (0 : ℝ)) = fun _ => 0 := by
        funext g
        simp [coordDeriv]
      simpa only [partialList, hderiv] using ih
omit [Fintype ι] in
private theorem partialList_one_of_ne_nil (l : List ι) (hl : l ≠ []) :
    partialList l (fun _ => (1 : ℝ)) = fun _ => 0 := by
  cases l with
  | nil => contradiction
  | cons i l =>
      have hderiv : coordDeriv i (fun _ => (1 : ℝ)) = fun _ => 0 := by
        funext g
        simp [coordDeriv]
      simpa only [partialList, hderiv] using
        (partialList_zero (ι := ι) l)
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ)
    (hα : 0 < ∑ i : ι, α i) :
    (∫ g, hermiteMulti α g ∂gaussianCouplings ι) = 0 := by
  classical
  have hlist : multiIndexList α ≠ [] := by
    intro h
    have hlen := multiIndexList_length α
    rw [h] at hlen
    simp at hlen
    omega
  have hpartial : partialMulti α (fun _ => (1 : ℝ)) = fun _ => 0 := by
    exact partialList_one_of_ne_nil _ hlist
  have hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ C : ℝ, 0 < C ∧ ∀ g,
      |partialMulti η (fun _ => (1 : ℝ)) g| ≤
        C * Real.exp (C * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro η _
    refine ⟨1, by norm_num, ?_⟩
    intro g
    have hbound : |partialMulti η (fun _ => (1 : ℝ)) g| ≤ 1 := by
      by_cases hη : multiIndexList η = []
      · simp [partialMulti, hη, partialList]
      · rw [partialMulti, partialList_one_of_ne_nil _ hη]
        simp
    have hexp : (1 : ℝ) ≤ Real.exp ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (norm_nonneg (WithLp.toLp 2 g : EuclideanSpace ℝ ι)))
    simpa only [one_mul] using hbound.trans hexp
  have h := hermite_coefficient_ibp α (by fun_prop) hgrowth
  simpa only [mul_one, hpartial, integral_zero] using h
end SYK.GaussianChaos
