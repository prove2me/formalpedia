-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedOccupationLowerIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:14:55.394005+00:00
-- url     : https://prove2.me/submissions/9333186e-d0d9-4769-887c-9b2bd4087ca2

import Theorems.hex_82.hex_e9.Thm_Kyprianou_Ch05_passageWeightedOccupationJointVersionsV1
import Theorems.hex_21.hex_39.Thm_Kyprianou_Ch05_killedPotentialWeightedTailLIntegralV1
import Theorems.hex_13.hex_e0.Thm_Kyprianou_Ch05_killedPathWeightedOccupationActualClockV1
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-beta*z)) ∂(U alpha)) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w : Omega, ENNReal.ofReal
        (if PassageFinite Y death x w ∧
            ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : WithTop NNReal) < death w
          then Real.exp (-alpha * ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : ℝ)
            - beta * Y (passageFiniteTime Y death x w + r.toNNReal) w) else 0) ∂P ∂volume  := by
  classical
  obtain ⟨F,G,hF,hG,hFn,hGn,hFG⟩ :=
    passageWeightedOccupationJointVersionsV1 P Y death eta hKilled alpha beta x hx
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockNonnegativeV1 x hx
  have hpath : ∀ᵐ w ∂P,
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (F (t,w)) ∂volume) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (G (r,w)) ∂volume := by
    filter_upwards [hFG,hKilled.1.2] with w hw hm
    have hz : Y 0 w = 0 := congrFun hKilled.1.1.start_zero w
    let g : ℝ → ENNReal := fun t => ENNReal.ofReal (Real.exp (-alpha*t-beta*Y t.toNNReal w))
    have h := killedPathWeightedOccupationActualClockV1 Y death w hm hz x hx
      (T (fun t => Y t w)) (hT _ hm hz) g
    calc
      _ = ∫⁻ t in Ici (0 : ℝ), if x < Y t.toNNReal w ∧
          (t.toNNReal : WithTop NNReal) < death w then g t else 0 ∂volume := by
        apply lintegral_congr
        intro t
        rw [(hw t).1]
        split_ifs <;> simp [g]
      _ = _ := h.trans (by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hnn : ((passageFiniteTime Y death x w : ℝ) + r).toNNReal =
            passageFiniteTime Y death x w + r.toNNReal := by
          rw [Real.toNNReal_add (NNReal.coe_nonneg _) hr.le]
          simp
        rw [(hw r).2]
        split_ifs <;> simp [g,hnn,NNReal.coe_add,Real.coe_toNNReal r hr.le])
  rw [killedPotentialWeightedTailLIntegralV1 P Y death eta d Pi Phi hKilled
    hTriplet hLaplaceLaw U hPotential alpha beta x ha]
  calc
    _ = ∫⁻ t in Ici (0 : ℝ), ∫⁻ w, ENNReal.ofReal (F (t,w)) ∂P ∂volume := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [hFG] with w hw
      rw [(hw t).1]
      split_ifs <;> simp
    _ = ∫⁻ w, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (F (t,w)) ∂volume ∂P :=
      lintegral_lintegral_swap hF.ennreal_ofReal.aemeasurable
    _ = ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (G (r,w)) ∂volume ∂P :=
      lintegral_congr_ae hpath
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, ENNReal.ofReal (G (r,w)) ∂P ∂volume :=
      (lintegral_lintegral_swap hG.ennreal_ofReal.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro r
      apply lintegral_congr_ae
      filter_upwards [hFG] with w hw
      rw [(hw r).2]
