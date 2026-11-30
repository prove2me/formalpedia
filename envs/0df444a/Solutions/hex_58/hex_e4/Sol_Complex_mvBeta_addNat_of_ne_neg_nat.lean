-- Prove2me | solution 1 for Complex.mvBeta_addNat_of_ne_neg_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:13.548273+00:00
-- url     : https://prove2.me/submissions/bc04c800-3bbe-45af-9c89-c523018d7b0a

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Theorems.hex_a2.hex_36.Thm_Complex_one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat


set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution {b : ι → ℂ}
    (hb : ∀ i (k : ℕ), b i ≠ -(k : ℂ))
    (m : ι → ℕ) :
    mvBeta (fun i : ι => b i + (m i : ℂ)) * (ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) =
    mvBeta b * ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      simp [mvBeta]
  | inr hι =>
      let _ := hι
      have hcoord (i : ι) :
          Gamma (b i + (m i : ℂ)) =
            (ascPochhammer ℂ (m i)).eval (b i) * Gamma (b i) := by
        apply (div_eq_iff (Gamma_ne_zero (hb i))).mp
        exact Gamma_add_nat_div_Gamma_eq (b i) (hb i)
      have hsum_add :
          ∑ i, (b i + (m i : ℂ)) = (∑ i, b i) + (∑ i, m i : ℕ) := by
        simp [Finset.sum_add_distrib]
      have hprod :
          ∏ i, Gamma (b i + (m i : ℂ)) =
            (∏ i, (ascPochhammer ℂ (m i)).eval (b i)) * ∏ i, Gamma (b i) := by
        simp_rw [hcoord, Finset.prod_mul_distrib]
      have hrec := one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat
        (∑ i, b i) (∑ i, m i)
      simp only [mvBeta, hsum_add, hprod, div_eq_mul_inv]
      calc
        ((∏ i, (ascPochhammer ℂ (m i)).eval (b i)) * ∏ i, Gamma (b i)) *
              (Gamma ((∑ i, b i) + (∑ i, m i : ℕ)))⁻¹ *
              (ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) =
            (∏ i, (ascPochhammer ℂ (m i)).eval (b i)) * (∏ i, Gamma (b i)) *
              ((ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) *
                (Gamma ((∑ i, b i) + (∑ i, m i : ℕ)))⁻¹) := by ring
        _ = (∏ i, (ascPochhammer ℂ (m i)).eval (b i)) * (∏ i, Gamma (b i)) *
              (Gamma (∑ i, b i))⁻¹ := by rw [← hrec]
        _ = (∏ i, Gamma (b i)) * (Gamma (∑ i, b i))⁻¹ *
              ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by ring
end Complex
