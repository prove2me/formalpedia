-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:13.318166+00:00
-- url     : https://prove2.me/submissions/fe92067f-7726-440f-ad49-e38b285ca673

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_d0.hex_94.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivWithinAt_comp
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    HasDerivAt (scalarSeries c) (∑' n, c n * n * r ^ (n - 1)) r := by
  have ha : ‖(r : ℂ)‖ < 2 * π := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have hd := (hc.hasDerivWithinAt_comp
    (hasDerivAt_ofReal r).hasDerivWithinAt (S := univ) ha).hasDerivAt (by simp)
  have hp (n : ℕ) : cubicPowDerivative (r : ℂ) 1 n = n * (r : ℂ) ^ (n - 1) := by
    have h := (hasDerivAt_id (r : ℂ)).fun_pow' n
    simpa only [cubicPowDerivative, Nat.pred_eq_sub_one, mul_one, id_eq] using
      h.unique ((hasDerivAt_id (r : ℂ)).pow n)
  have he (x : ℝ) : algebraSeries c (x : ℂ) = (scalarSeries c x : ℂ) := by
    simp only [algebraSeries, scalarSeries, Complex.ofReal_tsum, Complex.ofReal_mul,
      Complex.ofReal_pow, smul_eq_mul]
  have hd' : HasDerivAt (fun x ↦ (scalarSeries c x : ℂ))
      ((∑' n, c n * n * r ^ (n - 1) : ℝ) : ℂ) r := by
    simpa only [he, hp, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, smul_eq_mul, mul_assoc] using hd
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd')
end NonnegativeSeries
end UnitaryProducts.PaperProof
