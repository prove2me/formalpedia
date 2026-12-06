-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.weakPassageExponentialSupRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T00:52:15.435815+00:00
-- url     : https://prove2.me/submissions/a4807293-4a8a-433f-9568-36c1218ab289

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_61.hex_9d.Thm_Kyprianou_Ch09_AppellLane_sourceMeasuredWeakSupRestart
import Theorems.hex_8d.hex_0e.Thm_Kyprianou_Ch09_AppellLane_rawFiniteSupObserver
import Theorems.hex_71.hex_df.Thm_Kyprianou_Ch09_AppellLane_actualExpMaximumAEMeasurable
import Theorems.hex_86.hex_dd.Thm_Kyprianou_Ch09_AppellLane_outerLawOfMonotoneObservation
import Theorems.hex_0f.hex_11.Thm_Kyprianou_Ch09_AppellLane_canonicalMeasurableExponentialClock
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Arbitrary outer-law clocks are used only through the law of the observed
supremum. The strong Markov restart is applied to a genuine measurable clock. -/
theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q)
    (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (a x : ℝ) (g : ℝ → ℝ) (hg : Measurable g),
    Integrable (fun p : Ω × E =>
      if a ≤ x + expMaximum X e p then g (x + expMaximum X e p) else 0)
      (P.prod ν) →
    (∫ w, match firstWeakAbove (fun t ξ => x + X t ξ) a w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) *
          (∫ p : Ω × E, g ((x + X t w) + expMaximum X e p) ∂(P.prod ν)) ∂P) =
    (∫ p : Ω × E, if a ≤ x + expMaximum X e p then
      g (x + expMaximum X e p) else 0 ∂(P.prod ν)) := by
  intro Ω E _ _ P _ ν _ F X e q hX hq hExp hY a x g hg hI
  let μ := ProbabilityTheory.expMeasure q
  let e₀ : ℝ → WithTop ℝ≥0 := fun r => (r.toNNReal : WithTop ℝ≥0)
  obtain ⟨hμ,he₀,hLaw₀⟩ := Kyprianou.Ch09.AppellLane.canonicalMeasurableExponentialClock q hq
  letI : IsProbabilityMeasure μ := hμ
  have hH₀ : ExponentialHorizon μ q e₀ := Or.inr ⟨hq,hLaw₀⟩
  let M := μ.map e₀
  obtain ⟨hMprob,hM⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward μ q e₀
    he₀.aemeasurable hH₀
  letI : IsProbabilityMeasure M := hMprob
  have hM' (s : ℝ≥0) : M {r | (s : WithTop ℝ≥0) < id r} =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))) := hM s
  have hFin : ∀ᵐ r ∂M, r ≠ ⊤ :=
    (Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite M q hq hM).mono fun _ h => h.2
  have hNull : M {r | id r = ⊤} = 0 := by
    simpa only [ae_iff, not_not, id] using hFin
  obtain ⟨G,hG,hGgeom⟩ := Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
  have hYM := Kyprianou.Ch09.AppellLane.actualExpMaximumAEMeasurable
    P M F X hX id measurable_id.aemeasurable hNull G hG hGgeom
  have hmono : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => pathSupAt X t w) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    intro s t hst
    have hs (v : ℝ≥0) : pathSupAt X (v : WithTop ℝ≥0) w =
        sSup ((fun r => X r w) '' Iic v) := by
      unfold pathSupAt
      rw [show {r : ℝ≥0 | (r : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)} = Iic v from
        Set.ext (fun _ => WithTop.coe_le_coe)]
    change pathSupAt X (s : WithTop ℝ≥0) w ≤ pathSupAt X (t : WithTop ℝ≥0) w
    rw [hs,hs]
    apply csSup_le
    · exact ⟨X s w,s,self_mem_Iic,rfl⟩
    · rintro _ ⟨r,hr,rfl⟩
      apply le_csSup
      · have hset : ((fun u => X u w) '' Iic t) = {z | ∃ u : ℝ≥0, u ≤ t ∧ z = X u w} := by
          ext z
          constructor
          · rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,rfl⟩
          · rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,rfl⟩
        rw [hset]
        exact Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun u => X u w) hw t
      · exact ⟨r,hr.trans hst,rfl⟩
  have hLaw : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) :=
    hExp.elim (fun h => False.elim (hq.ne' h.1)) (fun h => h.2)
  have hEq : (P.prod ν).map (expMaximum X e) = (P.prod M).map (expMaximum X id) :=
    Kyprianou.Ch09.AppellLane.outerLawOfMonotoneObservation P ν M q hq e id hLaw hM'
      (fun w t => pathSupAt X t w) hmono hY hYM
  let k : ℝ → ℝ := fun y => if a ≤ x+y then g (x+y) else 0
  have hk : Measurable k := (hg.comp (measurable_const.add measurable_id)).ite
    (measurableSet_le measurable_const (measurable_const.add measurable_id)) measurable_const
  have hIM : Integrable (fun p : Ω × WithTop ℝ≥0 => k (expMaximum X id p))
      (P.prod M) := by
    apply (integrable_map_measure hk.aestronglyMeasurable hYM).mp
    rw [← hEq]
    exact (integrable_map_measure hk.aestronglyMeasurable hY).mpr hI
  have hAll (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ p : Ω × E, f (expMaximum X e p) ∂(P.prod ν)) =
      ∫ p : Ω × WithTop ℝ≥0, f (expMaximum X id p) ∂(P.prod M) := by
    rw [← integral_map hY hf.aestronglyMeasurable, hEq, integral_map hYM hf.aestronglyMeasurable]
  rw [hAll k hk]
  convert Kyprianou.Ch09.AppellLane.sourceMeasuredWeakSupRestart P M F X q hq hX hM
      a x g hg hIM using 1
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro w
  dsimp only
  induction firstWeakAbove (fun t ξ => x + X t ξ) a w using WithTop.recTopCoe with
  | top => rfl
  | coe t =>
    exact congrArg (fun u : ℝ => Real.exp (-q * (t : ℝ)) * u)
      (hAll (fun y => g ((x + X t w) + y)) (hg.comp (measurable_const.add measurable_id)))
