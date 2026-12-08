-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actual_earned_matches_canonical_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:54.007301+00:00
-- url     : https://prove2.me/submissions/2201e179-5413-48ea-8410-81c3b8339727

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x b : ℝ) (T : ℕ → Ω → ℝ≥0) (n : ℕ) (w : Ω) :
    (if (T n w : ℝ≥0∞) ≤ ruin L x T (barrierPayments L x b T) w then
      ENNReal.ofReal (Real.exp (-q*(T n w : ℝ))*barrierPayments L x b T n w) else 0) =
      pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n := by
  let X (t : ℝ≥0) := L.X t w
  let T' (n : ℕ) := T n w
  have hRecord (j : ℕ) : barrierRecord L x b T w j = pathBarrierRecord X T' x b j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change max (barrierRecord L x b T w j) _ = max (pathBarrierRecord X T' x b j) _
      rw [ih]
  have hPay (j : ℕ) : barrierPayments L x b T j w = pathBarrierPayment X T' x b j := by
    unfold barrierPayments pathBarrierPayment
    rw [hRecord,hRecord]
  have hRes (u : ℝ≥0) : reserve L x T (barrierPayments L x b T) u w =
      pathBarrierSurplus X T' x b u := by
    unfold reserve riskProcess paid pathBarrierSurplus
    simp only [hPay,X,T']
  have H : ((T n w : ℝ≥0∞) ≤ ruin L x T (barrierPayments L x b T) w) ↔
      ∀ t < T' n, 0 ≤ pathBarrierSurplus X T' x b t := by
    change ((T n w : ℝ≥0∞) ≤
      ⨅ t : ℝ≥0, ⨅ (_ : reserve L x T (barrierPayments L x b T) t w < 0), (t : ℝ≥0∞)) ↔ _
    simp only [le_iInf_iff, ENNReal.coe_le_coe,hRes,T']
    constructor
    · intro h t ht
      exact le_of_not_gt (fun h' => (not_le_of_gt ht) (h t h'))
    · intro h t ht
      exact le_of_not_gt (fun h' => (not_lt_of_ge (h t h')) ht)
  simpa only [H,hPay,pathBarrierEarned,X,T']
