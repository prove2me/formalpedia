-- Prove2me | solution 1 for DirichletTransform.regCarlsonR_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:15.629572+00:00
-- url     : https://prove2.me/submissions/5d0ed692-f708-455e-9efd-20ce4b5b1fde

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow
public import Theorems.hex_b2.hex_02.Thm_DirichletTransform_regCarlsonDirichletAverage_const


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (w : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    regCarlsonR n (fun _ => w) b = w ^ n / Gamma (∑ i, b i) := by
  rw [← regCarlsonDirichletAverage_pow n _ hb]
  exact regCarlsonDirichletAverage_const (fun x => x ^ n) w hb
end DirichletTransform
