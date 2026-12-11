-- Prove2me | solution 1 for Mata2024.Bridges.upperKilledRewardStopSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:49.730311+00:00
-- url     : https://prove2.me/submissions/2a1884c7-3f22-4d49-98fb-f73cae3a6329

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_57.hex_93.Thm_Mata2024_Bridges_upperReflectionRestartAtTime
import Theorems.hex_7a.hex_ca.Thm_Mata2024_Bridges_strictBelowShiftAfterDelay
import Theorems.hex_0d.hex_a7.Thm_Mata2024_Bridges_upperPathRealOccupationCut
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (α b x C : ℝ) (hα : 0<α) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (s : WithTop ℝ≥0) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let Y := U x X
    let V (t : ℝ≥0) := X (s.untopD 0+t)-X (s.untopD 0)
    let Y' := U (Y (s.untopD 0) ()) V
    let T := strictBelow Y 0 ()
    let T' := strictBelow Y' 0 ()
    let O (Z : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<(T:ℝ≥0∞) then Real.exp (-α*t)*f (Z t.toNNReal ()) else 0
    O Y T=O Y (min T s)+(if s≤T then disc α s else 0)*O Y' T' := by
  classical
  dsimp only
  let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
    b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
  let Y := U x X
  let V (t : ℝ≥0) := X (s.untopD 0+t)-X (s.untopD 0)
  let Y' := U (Y (s.untopD 0) ()) V
  let T := strictBelow Y 0 ()
  let T' := strictBelow Y' 0 ()
  let O (Z : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<(T:ℝ≥0∞) then Real.exp (-α*t)*f (Z t.toNNReal ()) else 0
  change O Y T=O Y (min T s)+(if s≤T then disc α s else 0)*O Y' T'
  rcases eq_or_ne s ⊤ with ht|ht
  · simp [ht,disc]
  by_cases hs : s≤T
  · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ht
    have hS (t : ℝ≥0) : Y (a+t) ()=Y' t () := by
      have h := Mata2024.Bridges.upperReflectionRestartAtTime X hX a b x t
      simpa only [Y,Y',U,V,← ha,WithTop.untopD_coe] using h
    have H (t : ℝ≥0) (h : t<a) : 0≤Y t () := by
      by_contra! hY
      have H' : T ≤ (t:WithTop ℝ≥0) := sInf_le ⟨t,hY,rfl⟩
      exact h.not_ge (WithTop.coe_le_coe.mp (ha.trans_le (hs.trans H')))
    have hClock := Mata2024.Bridges.strictBelowShiftAfterDelay
      (fun t => Y t ()) (fun t => Y' t ()) a 0 H hS
    change T=(a:WithTop ℝ≥0)+T' at hClock
    let u : ℝ≥0∞ := T'
    let v : ℝ≥0∞ := T
    let a' : ℝ≥0∞ := a
    have hClock' : v=a'+u := by
      by_cases h : T'=⊤
      · have ht' : T=⊤ := by simpa only [h,WithTop.add_top] using hClock
        rw [show v=⊤ from ht',show u=⊤ from h,add_top]
      · obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp h
        have E : T=((a+z:ℝ≥0):WithTop ℝ≥0) := by
          rw [hClock,←hz,WithTop.coe_add]
        rw [show v=((a+z:ℝ≥0):ℝ≥0∞) from E,
          show u=(z:ℝ≥0∞) from hz.symm,ENNReal.coe_add]
    obtain ⟨Z,hZm,hZ⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
    have hM (v : ℝ) (p : ℝ≥0→ℝ) (hp : IsCadlag p) (h0p : p 0=0) :
        Measurable (fun t => f (U v p t ())) := by
      have hR (t : ℝ≥0) : ContinuousWithinAt (fun s => U v p s ()) (Ici t) t :=
        continuousWithinAt_const.sub ((continuousWithinAt_const.max
          ((Noba2021.Bridges.runningSupForCadlag p hp h0p).2.2 t)).sub (hp t).1)
      have h := hZm.comp (measurable_const.prodMk measurable_id :
        Measurable (fun t : ℝ≥0 => ((fun u => U v p u ()),t)))
      change Measurable (fun t => Z ((fun u => U v p u ()),t)) at h
      rw [funext (hZ _ hR)] at h
      exact hf.comp h
    obtain ⟨hVp,hV₀⟩ := Noba2021.Bridges.cadlagTimeShift X hX (s.untopD 0)
    have hY := Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hM x X hX h0)
      (fun t => hB (Y t ())) (a'+u)
    have hY' := Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _
      (hM (Y (s.untopD 0) ()) V hVp hV₀) (fun t => hB (Y' t ())) u
    rw [show disc α s=Real.exp (-α*(a:ℝ)) from by rw [←ha]; exact if_neg WithTop.coe_ne_top,
      if_pos hs,min_eq_right hs]
    have K := Mata2024.Bridges.upperPathRealOccupationCut α a u
      (fun t => f (Y t ())) (fun t => f (Y t ())) (fun t => f (Y' t ()))
      (fun _ _ => rfl) (fun t => congrArg f (hS t)) hY.1 hY'.1
    dsimp only [O]
    rw [←ha]
    convert K using 1
    · apply setIntegral_congr_fun measurableSet_Ici
      intro t _
      exact agreeIte (by change (t.toNNReal:ℝ≥0∞) < v ↔ (t.toNNReal:ℝ≥0∞) < a'+u; rw [hClock']) _ _
    · congr 1
      all_goals try congr 1
      all_goals try rfl
      all_goals first
      | (funext t; exact agreeIte Iff.rfl _ _)
      | (apply setIntegral_congr_fun measurableSet_Ici; intro t ht; exact agreeIte Iff.rfl _ _)
  · rw [min_eq_left (le_of_not_ge hs),if_neg hs,zero_mul,add_zero]
