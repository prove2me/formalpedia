-- Prove2me | solution 1 for Kyprianou.Ch05.upperCreepingLowerMarkDiscountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:22:05.544722+00:00
-- url     : https://prove2.me/submissions/5951b53b-4ef1-45e7-9560-a6b7a319f3ef

import Theorems.hex_35.hex_7a.Thm_Kyprianou_Ch05_killedClockSurvivesIffFiniteV1
import Theorems.hex_b8.hex_61.Thm_Kyprianou_Ch05_strictPassageClockMonotoneLevelV1
import Theorems.hex_3d.hex_13.Thm_Kyprianou_Ch05_killedPathRandomClockSurvivalV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- For a surviving exact upper hit, the lower clock necessarily survives. The path-clock survival formula identifies its mass intersected with any measurable lower stopped mark with the corresponding discounted path integral. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (K : ℝ × (NNReal → ℝ) → ENNReal)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0)
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x) (B : Set ℝ) (hB : MeasurableSet B) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
      PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
      ∫⁻ w, if Y (s w) w ∈ B then K (x,fun t => Y t w) else 0 ∂P := by
  classical
  dsimp only
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  let Tx : (NNReal → ℝ) → ENNReal := fun f => T (x,f)
  let Tr : (NNReal → ℝ) → ENNReal := fun f => T (r,f)
  let C : Set (NNReal → ℝ) := {f | E (f,(Tx f).toNNReal) = x ∧ E (f,(Tr f).toNNReal) ∈ B}
  have hx : 0 < x := hr.trans_le hrx
  have hTx : Measurable Tx := hTm.comp (measurable_const.prodMk measurable_id)
  have hTr : Measurable Tr := hTm.comp (measurable_const.prodMk measurable_id)
  have hC : MeasurableSet C :=
    (measurableSet_eq_fun (hEm.comp (measurable_id.prodMk
      (ENNReal.measurable_toNNReal.comp hTx))) measurable_const).inter
    (hB.preimage (hEm.comp (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hTr))))
  have he : {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
      PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =ᵐ[P]
      {w | W w ∈ C ∧ Tx (W w) < (death w : ENNReal)} := by
    filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae] with w hm hc
    let f := W w
    have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
    have hcx := killedClockSurvivesIffFiniteV1 Y death x w (Tx f) (hT x f hx hm hz)
    have hcr := killedClockSurvivesIffFiniteV1 Y death r w (Tr f) (hT r f hr hm hz)
    have hle := strictPassageClockMonotoneLevelV1 f hm hz r x hr hrx T hT
    apply propext
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ Tx f < (death w : ENNReal))
    by_cases hd : Tx f < (death w : ENNReal)
    · have hrd : Tr f < (death w : ENNReal) := hle.trans_lt hd
      unfold passageOvershoot
      rw [hcx.2 hd,hcr.2 hrd]
      simp only [C,Set.mem_setOf_eq,hcx.1,hcr.1,hd,hrd,true_and,and_true,
        passageOvershoot,sub_eq_zero]
      change (_ ∧ _) ↔ (E (f,(Tx f).toNNReal) = x ∧ E (f,(Tr f).toNNReal) ∈ B)
      rw [hE f (fun t => (hc t).1),hE f (fun t => (hc t).1)]
    · simp [hcx.1,hd]
  rw [measure_congr he,killedPathRandomClockSurvivalV1 P Y death eta hKilled Tx hTx C hC]
  let F : (NNReal → ℝ) → ENNReal := fun f =>
    if f ∈ C ∧ Tx f ≠ ⊤ then ENNReal.ofReal (Real.exp (-eta*(Tx f).toReal)) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact hC.inter (measurableSet_eq_fun hTx measurable_const).compl
    · fun_prop
    · exact measurable_const
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  trans (∫⁻ f, F f ∂(P.map W))
  · apply lintegral_congr
    intro f
    unfold F
    split_ifs <;> rfl
  rw [lintegral_map' hF.aemeasurable hW]
  apply lintegral_congr_ae
  filter_upwards [hKilled.1.1.cadlag_ae] with w hw
  rw [hK x (W w)]
  dsimp [F,C,Tx,Tr]
  have hmark : E (W w,(T (r,W w)).toNNReal) = Y (T (r,W w)).toNNReal w := hE (W w) (fun t => (hw t).1) _
  by_cases hb : Y (T (r,W w)).toNNReal w ∈ B
  · have hb' : E (W w,(T (r,W w)).toNNReal) ∈ B := by simpa only [hmark] using hb
    simp only [if_pos hb,hb',and_true,true_and,hx]
    split_ifs <;> tauto
  · have hb' : ¬ E (W w,(T (r,W w)).toNNReal) ∈ B := by simpa only [hmark] using hb
    simp only [hb',and_false,false_and,if_false]
    change 0 = if Y (T (r,W w)).toNNReal w ∈ B then _ else 0
    rw [if_neg hb]
