-- Prove2me | solution 1 for DirichletTransform.norm_carlsonRPolynomialNumerator_le_pochhammer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:04.822523+00:00
-- url     : https://prove2.me/submissions/959628ec-1ce7-4cfe-b552-945bdb1c1068

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Theorems.hex_42.hex_f2.Thm_Complex_norm_ascPochhammer_eval_le_ascPochhammer
public import Theorems.hex_fd.hex_ba.Thm_DirichletTransform_carlsonRPolynomialNumerator_eq_sum_piAntidiag
public import Theorems.hex_91.hex_19.Thm_ascPochhammer_eval_sum


set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (b z : ι → ℂ)
    {B : ι → ℝ} (hb : ∀ i, ‖b i‖ ≤ B i)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (ascPochhammer ℝ n).eval (∑ i, B i) * r ^ n := by
  rw [carlsonRPolynomialNumerator_eq_sum_piAntidiag, carlsonGeneratingCoeff]
  have hp (m : ι → ℕ) (i : ι) :
      ‖(ascPochhammer ℂ (m i)).eval (b i)‖ ≤ (ascPochhammer ℝ (m i)).eval (B i) :=
    norm_ascPochhammer_eval_le_ascPochhammer (b i) (m i) (hb i)
  calc
    _ ≤ ∑ m ∈ piAntidiag univ n,
        (Nat.multinomial univ m : ℝ) * (∏ i, (ascPochhammer ℝ (m i)).eval (B i)) * r ^ n := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro m hm
      have hsum : ∑ i, m i = n := (mem_piAntidiag.mp hm).1
      have hnodes : ‖∏ i, z i ^ m i‖ ≤ r ^ n := by
        rw [Complex.norm_prod]
        calc
          _ ≤ ∏ i, r ^ m i := prod_le_prod (fun _ _ => norm_nonneg _)
            (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _)
          _ = _ := by rw [prod_pow_eq_pow_sum, hsum]
      have hparams : ‖∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ ≤
          ∏ i, (ascPochhammer ℝ (m i)).eval (B i) := by
        rw [Complex.norm_prod]
        exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hp m i)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (Nat.multinomial univ m : ℝ) * r ^ n *
            ∏ i, (ascPochhammer ℝ (m i)).eval (B i) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hnodes (by positivity)) hparams
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [← sum_mul, ascPochhammer_eval_sum]
end DirichletTransform
