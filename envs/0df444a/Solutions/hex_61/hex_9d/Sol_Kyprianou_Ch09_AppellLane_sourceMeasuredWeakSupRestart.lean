-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.sourceMeasuredWeakSupRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T00:21:05.831634+00:00
-- url     : https://prove2.me/submissions/f3be7470-7147-430c-bbee-70dd10e269aa

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_42.hex_c2.Thm_Kyprianou_Ch09_AppellLane_sourceActualSignedRestartIntegrable
import Theorems.hex_b5.hex_62.Thm_Kyprianou_Ch09_AppellLane_measuredWeakGatedPayoff
import Theorems.hex_8d.hex_0e.Thm_Kyprianou_Ch09_AppellLane_rawFiniteSupObserver
import Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
import Theorems.hex_dd.hex_2e.Thm_Kyprianou_Ch09_AppellLane_weakPassageIffRunningMaximum
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Theorems.hex_a1.hex_13.Thm_Kyprianou_Ch09_McKean_exponentialClockNoFiniteAtoms
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- The signed weak-passage restart on the law of a measured exponential clock. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hX : SourceModel P X F)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (a x : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hI : Integrable (fun p : Ω × WithTop ℝ≥0 =>
      if a ≤ x + expMaximum X id p then g (x + expMaximum X id p) else 0)
      (P.prod M)) :
    (∫ w, match firstWeakAbove (fun t ξ => x + X t ξ) a w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) *
          (∫ p : Ω × WithTop ℝ≥0, g ((x + X t w) + expMaximum X id p) ∂(P.prod M)) ∂P) =
    (∫ p : Ω × WithTop ℝ≥0, if a ≤ x + expMaximum X id p then
      g (x + expMaximum X id p) else 0 ∂(P.prod M)) := by
  let τ := firstWeakAbove X (a-x)
  have hPass : firstWeakAbove (fun t ξ => x + X t ξ) a = τ := by
    funext w
    unfold τ firstWeakAbove
    congr 1
    ext t
    simp only [mem_setOf_eq, sub_le_iff_le_add']
  let T := fun w => (τ w).untopD (0 : ℝ≥0)
  let U := fun w => (T w, X (T w) w)
  let W := fun w r => X (T w+r) w - X (T w) w
  let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
  let D := {w | τ w ≠ ⊤}
  have hStop (b : ℝ) := Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop P F X hX b
  obtain ⟨hτ,_,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX τ (hStop (a-x))
  have hC : MeasurableSet C := measurableSet_lt (hτ.comp measurable_fst) measurable_snd
  have hD : MeasurableSet D := ((measurableSet_singleton _).preimage hτ).compl
  obtain ⟨G,hGm,hG⟩ := Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
  have hMtop : ∀ᵐ s ∂M, s ≠ ⊤ :=
    (Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite M q hq hM).mono fun _ h => h.2
  have hAtom := Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms M q hM
  have hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    exact ⟨by simp [hX.1.start_zero], fun t => (hw t).1,
      fun t => by
        convert Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun r => X r w) hw t using 1
        ext z
        constructor
        · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩
        · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩⟩
  have hWeak := Kyprianou.Ch09.AppellLane.weakPassageIffRunningMaximum P F X hX hStop (a-x)
    (hPath.mono fun _ h => h.2.2)
  obtain ⟨hGate,hObs⟩ := Kyprianou.Ch09.AppellLane.measuredWeakGatedPayoff
    P M X G hG hMtop hAtom hPath a x g hτ hWeak
  let H := fun p : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 =>
    g (x + p.1.1.2 + G (p.1.2,p.2))
  have hHm : Measurable H := hg.comp
    ((measurable_const.add (measurable_snd.comp (measurable_fst.comp measurable_fst))).add
      (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let L := fun p : Ω × WithTop ℝ≥0 => H ((U p.1,W p.1),p.2-(T p.1 : WithTop ℝ≥0))
  have hL : Integrable L ((P.prod M).restrict C) :=
    (integrable_indicator_iff hC).mp (hI.congr hGate.symm)
  have hLaw : ExponentialHorizon M q id := Or.inr ⟨hq,hM⟩
  have hRun := Kyprianou.Ch09.AppellLane.sourceActualSignedRestartIntegrable
      P M F X hX id q measurable_id.aemeasurable hLaw τ (hStop (a-x)) H hHm
  have hRun' : (∫ p, C.indicator L p ∂(P.prod M)) =
      ∫ w, Real.exp (-q*(T w : ℝ)) *
       (∫ r : Ω × WithTop ℝ≥0, H ((U w,fun s => X s r.1),r.2) ∂(P.prod M)) ∂(P.restrict D) := by
    simp only [Measure.map_id] at hRun
    exact hRun hL
  rw [hPass]
  calc
    _ = (∫ w, Real.exp (-q*(T w : ℝ)) *
      (∫ r : Ω × WithTop ℝ≥0, H ((U w,fun s => X s r.1),r.2) ∂(P.prod M)) ∂(P.restrict D)) := by
      rw [← integral_indicator hD]
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro w
      dsimp only
      induction h : τ w using WithTop.recTopCoe with
      | top =>
        have hn : w ∉ D := fun hw => hw h
        rw [Set.indicator_of_notMem hn]
      | coe t =>
        have hd : w ∈ D := fun he => WithTop.coe_ne_top (h.symm.trans he)
        rw [Set.indicator_of_mem hd]
        have hT : T w = t := by
          dsimp only [T]
          rw [h,WithTop.untopD_coe]
        have hin : (∫ p : Ω × WithTop ℝ≥0, g (x + X t w + expMaximum X id p) ∂(P.prod M)) =
            ∫ r : Ω × WithTop ℝ≥0, H ((U w,fun s => X s r.1),r.2) ∂(P.prod M) :=
          integral_congr_ae (hObs.mono fun r hr => by simp only [H,U,hT,hr])
        calc
          _ = Real.exp (-q * (t : ℝ)) *
              (∫ r : Ω × WithTop ℝ≥0, H ((U w,fun s => X s r.1),r.2) ∂(P.prod M)) :=
            congrArg (fun u : ℝ => Real.exp (-q * (t : ℝ)) * u) hin
          _ = _ := congrArg (fun u : ℝ≥0 => Real.exp (-q * (u : ℝ)) *
              (∫ r : Ω × WithTop ℝ≥0, H ((U w,fun s => X s r.1),r.2) ∂(P.prod M))) hT.symm
    _ = _ := hRun'.symm.trans (integral_congr_ae hGate)
