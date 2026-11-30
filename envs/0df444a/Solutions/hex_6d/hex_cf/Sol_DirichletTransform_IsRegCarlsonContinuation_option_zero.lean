-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.option_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:56:27.17917+00:00
-- url     : https://prove2.me/submissions/049dda88-28cd-4f0c-bd54-324cfa95362f

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
public import Theorems.hex_de.hex_5b.Thm_DirichletTransform_regCarlsonR_option_zero
public import Theorems.hex_a9.hex_e0.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_taylor


set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution [Nonempty ι]
    {A : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : Option ι → ℂ} (hz : ‖fun i => z i - A‖ < R)
    {G : (Option ι → ℂ) → ℂ} {H : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hH : IsRegCarlsonContinuation f (z ∘ some) H)
    {b : Option ι → ℂ} (hb : b none = 0) : G b = H (b ∘ some) := by
  have hz' : ‖fun i : ι => z (some i) - A‖ < R := by
    refine lt_of_le_of_lt ?_ hz
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (fun j => z j - A) (some i))
  rw [hG.eq_taylor hf hz, hH.eq_taylor hf hz']
  unfold regCarlsonTaylorSeries
  apply tsum_congr
  intro n
  rw [regCarlsonR_option_zero n hb]
  rfl
end IsRegCarlsonContinuation
end DirichletTransform
