-- Prove2me | solution 1 for Kyprianou.Ch05.discountedMarkedRestartIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:01.7505+00:00
-- url     : https://prove2.me/submissions/1b44f969-e833-4e1a-a917-1e3e0acb3d68

import Theorems.hex_36.hex_ec.Thm_Kyprianou_Ch05_strictPassageDiscountRestartV1
import Theorems.hex_3a.hex_ff.Thm_Kyprianou_Ch05_weightedStoppedProductLIntegralV1
import Theorems.hex_40.hex_27.Thm_Kyprianou_Ch05_strictClockStoppedProductV1
import Theorems.hex_c0.hex_6a.Thm_Kyprianou_Ch05_pathClockStoppedMarkAEMeasurableV1
import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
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
/-- The stopped mark product law and pointwise discounted restart factorisation convert an upper creeping weight on marked lower crossings into the expected residual-gap creeping probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t => Y t w))
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (K : ℝ × (NNReal → ℝ) → ENNReal) (hKm : Measurable K)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0)
    (hKI : ∀ x : ℝ, 0 < x → (∫⁻ f, K (x,f) ∂(P.map (fun w t => Y t w))) =
      ENNReal.ofReal (creepingProbability P Y death x))
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x)
    (B : Set ℝ) (hB : MeasurableSet B) (hBx : B ⊆ Iio x)
    (hfin : ∀ᵐ w ∂P, T (r,fun t => Y t w) ≠ ⊤) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    (∫⁻ w, if Y (s w) w ∈ B then K (x,fun t => Y t w) else 0 ∂P) =
    ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
      ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P := by
  classical
  dsimp only
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  let s : Omega → NNReal := fun w => (T (r,W w)).toNNReal
  let I : Omega → NNReal × ℝ := fun w => (s w,Y (s w) w)
  let V : Omega → (NNReal → ℝ) := fun w u => Y (s w+u) w-Y (s w) w
  let D : NNReal × ℝ → ENNReal := fun m =>
    if m.2 ∈ B then ENNReal.ofReal (Real.exp (-eta*(m.1 : ℝ))) else 0
  let H : (NNReal × ℝ) × (NNReal → ℝ) → ENNReal := fun z => K (x-z.1.2,z.2)
  have hD : Measurable D := Measurable.ite (hB.preimage measurable_snd)
    (by fun_prop) measurable_const
  have hH : Measurable H := hKm.comp
    ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  letI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW
  have hTr : Measurable (fun f : NNReal → ℝ => T (r,f)) :=
    hTm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hV⟩ := pathClockStoppedMarkAEMeasurableV1 P Y hKilled.1.1 _ hTr
  have hprod := strictClockStoppedProductV1 P Y hKilled.1.1 hKilled.1.2 r hr T hTm hT hfin
  have he : (∫⁻ w, if Y (s w) w ∈ B then K (x,W w) else 0 ∂P) =
      ∫⁻ w, D (I w)*H (I w,V w) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hStrict,hKilled.1.1.cadlag_ae] with w hs hc
    by_cases hb : Y (s w) w ∈ B
    · rw [if_pos hb]
      exact strictPassageDiscountRestartV1 (W w) hs (congrFun hKilled.1.1.start_zero w)
        (fun t => (hc t).1) (s w) x eta (hr.trans_le hrx) (hBx hb) T hT E hE K hK |>.trans
          (by simp [D,I,H,V,hb,W])
    · simp [D,I,hb]
  rw [he,weightedStoppedProductLIntegralV1 P I V (P.map W) hI hV hprod D H hD hH]
  let G : NNReal × ℝ → ENNReal := fun m => D m * ENNReal.ofReal
    (if 0 < x-m.2 then creepingProbability P Y death (x-m.2) else 0)
  have hG : Measurable G := hD.mul (ENNReal.measurable_ofReal.comp
    ((creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled).comp
      (measurable_const.sub measurable_snd)))
  have hEq : (∫⁻ m, D m*(∫⁻ f, H (m,f) ∂(P.map W)) ∂(P.map I)) =
      ∫⁻ m, G m ∂(P.map I) := by
    apply lintegral_congr
    intro m
    by_cases hb : m.2 ∈ B
    · have hpos : 0 < x-m.2 := sub_pos.mpr (hBx hb)
      simp only [G,if_pos hpos,H]
      exact congrArg (D m * ·) (hKI (x-m.2) hpos)
    · simp [G,D,hb]
  rw [hEq,lintegral_map' hG.aemeasurable hI]
  apply lintegral_congr
  intro w
  by_cases hb : Y (s w) w ∈ B
  · have hpos : 0 < x-Y (s w) w := sub_pos.mpr (hBx hb)
    change D (I w) * ENNReal.ofReal (if 0 < x-Y (s w) w then creepingProbability P Y death (x-Y (s w) w) else 0) = _
    rw [if_pos hpos]
    simp only [D,I,if_pos hb]
    change _ = if Y (s w) w ∈ B then _ else 0
    rw [if_pos hb]
  · change D (I w) * ENNReal.ofReal (if 0 < x-Y (s w) w then creepingProbability P Y death (x-Y (s w) w) else 0) = _
    simp only [D,I,if_neg hb,zero_mul]
    change _ = if Y (s w) w ∈ B then _ else 0
    rw [if_neg hb]
