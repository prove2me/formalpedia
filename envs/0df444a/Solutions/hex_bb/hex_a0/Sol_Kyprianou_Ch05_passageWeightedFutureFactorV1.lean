-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedFutureFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:30:15.569466+00:00
-- url     : https://prove2.me/submissions/429f89a6-aa27-4f7e-a947-4d9ac71cb9cf

import Theorems.hex_60.hex_97.Thm_Kyprianou_Ch05_passageWeightedFutureFactorOfZeroUnkilledExponentV1
import Theorems.hex_9c.hex_a0.Thm_Kyprianou_Ch05_unkilledPathClockFiniteOfPositiveExponentV1
import Theorems.hex_68.hex_55.Thm_Kyprianou_Ch05_killedPassageWeightedPayoffUnkilledClockV1
import Theorems.hex_5c.hex_23.Thm_Kyprianou_Ch05_unkilledStoppedExponentialPayoffFactorV1
import Theorems.hex_27.hex_12.Thm_Kyprianou_Ch05_jointMonotonePassageClockNonnegativeV1
import Theorems.hex_82.hex_e9.Thm_Kyprianou_Ch05_passageWeightedOccupationJointVersionsV1
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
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
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x) :
    ∀ s : NNReal,
      (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P) =
      Real.exp (-(s : Real) * (alpha + Phi beta)) * exponentialFirstPassageMoment P Y death alpha beta x := by
  classical
  by_cases hzero : Phi 1 = eta
  · exact passageWeightedFutureFactorOfZeroUnkilledExponentV1 P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw alpha beta x ha hb hx hzero
  · have hpos : eta < Phi 1 := lt_of_le_of_ne
      (passageExponentGeKillingV1 eta d Pi Phi hTriplet 1 (by norm_num)) (Ne.symm hzero)
    obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockNonnegativeV1
    have hTm' : Measurable (fun f => T (x,f)) :=
      hTm.comp (measurable_const.prodMk measurable_id)
    have hfin := unkilledPathClockFiniteOfPositiveExponentV1 P Y death eta Phi hKilled
      hLaplaceLaw hpos x hx (fun f => T (x,f)) (fun f => hT x f hx)
    obtain ⟨F,G,hF,hG,hFn,hGn,hFG⟩ :=
      passageWeightedOccupationJointVersionsV1 P Y death eta hKilled alpha beta x hx
    let g : NNReal → Omega → ℝ := fun s w =>
      if PassageFinite Y death x w ∧
        ((passageFiniteTime Y death x w+s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha*((passageFiniteTime Y death x w+s : NNReal) : ℝ)
          - beta*Y (passageFiniteTime Y death x w+s) w) else 0
    have hReal (s : NNReal) : (∫ w, g s w ∂P) =
        (∫⁻ w, ENNReal.ofReal (g s w) ∂P).toReal := by
      apply integral_eq_lintegral_of_nonneg_ae
      · exact ae_of_all _ fun w => by dsimp [g]; split_ifs <;> positivity
      · apply ((hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable :
          AEStronglyMeasurable (fun w => G ((s : ℝ),w)) P).congr
        filter_upwards [hFG] with w hw
        change G ((s : ℝ),w) = g s w
        simpa only [g,Real.toNNReal_coe] using (hw (s : ℝ)).2
    have hLower (s : NNReal) : (∫⁻ w, ENNReal.ofReal (g s w) ∂P) =
        ENNReal.ofReal (Real.exp (-(s : ℝ)*(alpha+Phi beta))) *
          ∫⁻ w, ENNReal.ofReal (g 0 w) ∂P := by
      have hK (u : NNReal) :=
        killedPassageWeightedPayoffUnkilledClockV1 P Y death eta hKilled
          x alpha beta (fun f => T (x,f)) hTm' (fun f => hT x f hx) hfin u
      have hS := unkilledStoppedExponentialPayoffFactorV1 P Y death eta Phi hKilled
        hLaplaceLaw x alpha beta hb hx T hTm hT hfin s
      dsimp only at hK hS
      change (∫⁻ w, ENNReal.ofReal (g s w) ∂P) = _
      rw [show (∫⁻ w, ENNReal.ofReal (g s w) ∂P) = _ from hK s]
      rw [hS]
      congr 1
      simpa only [g,add_zero] using (hK 0).symm
    have hZero : (∫ w, g 0 w ∂P) = exponentialFirstPassageMoment P Y death alpha beta x := by
      unfold exponentialFirstPassageMoment
      apply integral_congr_ae
      filter_upwards [hKilled.1.2] with w hm
      by_cases hf : PassageFinite Y death x w
      · have hc := strictKilledClockFromUnkilledV1 Y death x w (T (x,fun t => Y t w))
          (hT x _ hx hm (congrFun hKilled.1.1.start_zero w))
        by_cases ht : T (x,fun t => Y t w) < (death w : ENNReal)
        · rw [if_pos ht] at hc
          have he : passageFiniteTime Y death x w =
              (T (x,fun t => Y t w)).toNNReal := congrArg ENNReal.toNNReal hc
          have hn : T (x,fun t => Y t w) ≠ ⊤ := ne_top_of_lt ht
          have hlt : (passageFiniteTime Y death x w : ENNReal) < (death w : ENNReal) := by
            rw [he, ENNReal.coe_toNNReal hn]
            exact ht
          have hlt' : (passageFiniteTime Y death x w : WithTop NNReal) < death w := hlt
          simp only [g,add_zero,hf,true_and,if_pos hlt',if_true]
        · rw [if_neg ht] at hc
          exact (hf hc).elim
      · simp [g,hf]
    intro s
    change (∫ w, g s w ∂P) = _
    rw [hReal s,hLower s,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ← hReal 0,hZero]
