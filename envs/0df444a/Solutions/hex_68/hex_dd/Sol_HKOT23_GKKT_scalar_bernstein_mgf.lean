-- Prove2me | solution 1 for HKOT23.GKKT.scalar_bernstein_mgf
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:13.497704+00:00
-- url     : https://prove2.me/submissions/a1dbfbe6-7fbd-4c84-a448-4c97b6f39cfb

import Mathlib
import Theorems.hex_61.hex_e5.Thm_HKOT23_GKKT_bernstein_series_term_bound
import Theorems.hex_f4.hex_29.Thm_HKOT23_GKKT_hasSum_integral_exp
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ)=0)
    (hm : ∀ p : ℕ, 2 ≤ p → (∫ ω, |Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ))
    (t : ℝ) (ht : 6*|t| < 1)
    (he : Integrable (fun ω => Real.exp |t*Y ω|) μ) :
    (∫ ω, Real.exp (t*Y ω) ∂μ) ≤ Real.exp (27*t^2/(1-6*|t|)) := by
  let c : ℕ → ℝ := fun n => if n=0 then 1 else if n=1 then 0
    else 27*t^2*(6*|t|)^(n-2)
  have hg : HasSum (fun n : ℕ => 27*t^2*(6*|t|)^n)
      (27*t^2/(1-6*|t|)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 6*|t|) ht).mul_left (27*t^2)
  have hct : HasSum (fun n => c (n+2)) (27*t^2/(1-6*|t|)) := by
    simpa [c] using hg
  have hc : HasSum c (1+27*t^2/(1-6*|t|)) := by
    simpa [c,Finset.sum_range_succ] using hct.sum_range_add
  have hb (n : ℕ) : (∫ ω, (t*Y ω)^n/(n.factorial:ℝ) ∂μ) ≤ c n := by
    rcases n with _ | n
    · simp [c]
    rcases n with _ | n
    · simp [c,integral_const_mul,hmean]
    · have h := HKOT23.GKKT.bernstein_series_term_bound μ Y t n (by simpa using hm (n+2) (by omega))
      simpa [c,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  have hle := hasSum_le hb (HKOT23.GKKT.hasSum_integral_exp μ Y hY t he) hc
  exact hle.trans (by linarith [Real.add_one_le_exp (27*t^2/(1-6*|t|))])
