-- Prove2me | solution 1 for DirichletTransform.TwoVariable.tsum_quadraticSeries_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:16.587314+00:00
-- url     : https://prove2.me/submissions/9e955a7c-a57e-4417-babe-ed65a9d76d31

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Theorems.hex_d0.hex_aa.Thm_DirichletTransform_TwoVariable_sum_antidiagonal_quadraticSeriesCoeff
public import Theorems.hex_fd.hex_a3.Thm_DirichletTransform_TwoVariable_summable_norm_quadraticSeries

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a c w : ℂ) (hc : 1 / 2 ≤ c.re)
    (hw : 4 * (‖a‖ + 1) * ‖w‖ < 1 / 2) :
    (∑' m, ∑' k, quadraticSeriesCoeff a c m k * w ^ (2 * (m + k))) =
      ∑' n, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a + 1 - c) /
        ((ascPochhammer ℂ n).eval c * n.factorial)) * w ^ (2 * n) := by
  let f : ℕ × ℕ → ℂ := fun mk => quadraticSeriesCoeff a c mk.1 mk.2 * w ^ (2 * (mk.1 + mk.2))
  have hf : Summable f := (summable_norm_quadraticSeries a c w hc hw).of_norm
  have hs : Summable (fun p : Σ n : ℕ, Finset.antidiagonal n => f p.2.1) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  calc
    _ = ∑' p, f p := (hf.tsum_prod' (fun m => hf.prod_factor m)).symm
    _ = ∑' p : Σ n : ℕ, Finset.antidiagonal n, f p.2.1 :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f).symm
    _ = ∑' n, ∑ mk ∈ Finset.antidiagonal n, f mk := by
      rw [hs.tsum_sigma']
      · congr 1
        ext n
        rw [tsum_fintype]
        change (∑ b : Finset.antidiagonal n, f b.1) = _
        exact Finset.sum_finset_coe _ _
      · intro n
        exact (hasSum_fintype _).summable
    _ = _ := by
      apply tsum_congr
      intro n
      rw [Finset.sum_congr rfl (show ∀ mk ∈ Finset.antidiagonal n, f mk =
          quadraticSeriesCoeff a c mk.1 mk.2 * w ^ (2 * n) from
        fun mk hmk => by dsimp [f]; rw [Finset.mem_antidiagonal.mp hmk])]
      rw [← Finset.sum_mul, sum_antidiagonal_quadraticSeriesCoeff a c (by linarith)]
end DirichletTransform.TwoVariable
