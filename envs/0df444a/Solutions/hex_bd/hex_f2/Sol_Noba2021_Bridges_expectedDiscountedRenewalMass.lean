-- Prove2me | solution 1 for Noba2021.Bridges.expectedDiscountedRenewalMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:18:25.760669+00:00
-- url     : https://prove2.me/submissions/b60cbf7c-50ab-4180-a4e8-1c55cf8d0b88

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ n, Measurable (T n))
    (hS : Summable (fun n => ∫ ω, disc q (T n ω) ∂P)) :
    (∫⁻ ω, ∑' n, ENNReal.ofReal (disc q (T n ω)) ∂P) =
      ENNReal.ofReal (∑' n, ∫ ω, disc q (T n ω) ∂P) ∧
      ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (disc q (T n ω))) < ⊤ := by
  let f (n : ℕ) (ω : Ω) := disc q (T n ω)
  let F (ω : Ω) := ∑' n, ENNReal.ofReal (f n ω)
  have hc := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hb (n : ℕ) (ω : Ω) : 0 ≤ f n ω ∧ f n ω ≤ 1 :=
    (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 _
  have hm (n : ℕ) : Measurable (f n) := hc.comp (hT n)
  have hI (n : ℕ) : Integrable (f n) P :=
    Integrable.of_bound (hm n).aestronglyMeasurable 1
      (Eventually.of_forall (fun ω => by rw [Real.norm_of_nonneg (hb n ω).1]; exact (hb n ω).2))
  have he (n : ℕ) : ENNReal.ofReal (∫ ω, f n ω ∂P) = ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall (fun ω => (hb n ω).1))
  have H : (∫⁻ ω, F ω ∂P) = ENNReal.ofReal (∑' n, ∫ ω, f n ω ∂P) := by
    change (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂P) = _
    rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun ω => (hb n ω).1)) hS]
    simp_rw [he]
  have hFM : Measurable F := Measurable.tsum (fun n => (hm n).ennreal_ofReal)
  exact ⟨H,ae_lt_top' hFM.aemeasurable (H.trans_ne ENNReal.ofReal_ne_top)⟩
