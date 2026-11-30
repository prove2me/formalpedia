-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.shiftedTripleMeasurableVersions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:52:12.353989+00:00
-- url     : https://prove2.me/submissions/25a8ba27-0252-45e0-ae2d-cc27692b22fd

import Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Jointly measurable versions of the original and shifted triples,
with right-continuity in the finite chronological shift. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ t, Measurable (L t))
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w)) :
    ∃ V : Omega × WithTop NNReal → NNReal → Real × Real × NNReal,
      (∀ t, Measurable (fun z => V z t)) ∧
      (∀ᵐ w ∂P, ∀ T : WithTop NNReal,
        V (w,T) = ShiftedLocalTimeTriple X L (fun _ => T) w) ∧
      (∀ᵐ w ∂P, V (w,0) = OriginalLocalTimeTriple X L w) ∧
      ∀ᵐ w ∂P, ∀ s t : NNReal,
        ContinuousWithinAt (fun u : NNReal => V (w,(u : WithTop NNReal)) t) (Ici s) s := by
  classical
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  obtain ⟨D,hD,hDexact⟩ := WorkerC1.rawDrawdownOnCadlagPaths
  let x (w : Omega) (t : NNReal) := X t w
  let l (w : Omega) (t : NNReal) : Real := L t w
  let d (w : Omega) (t : NNReal) := D (x w) t
  have hxm : Measurable x := measurable_pi_lambda _ hX.1
  have hlm : Measurable l := measurable_pi_lambda _ (fun t => (hL t).coe_nnreal_real)
  have hdm : Measurable d := measurable_pi_lambda _ (fun t => (hD t).comp hxm)
  let S (z : Omega × WithTop NNReal) := z.2.untopD 0
  have hS : Measurable S := (WithTop.measurable_untopD 0).comp measurable_snd
  let V (z : Omega × WithTop NNReal) (t : NNReal) : Real × Real × NNReal :=
    if z.2 = ⊤ then (0,0,0) else
      (E (x z.1,S z+t)-E (x z.1,S z), E (d z.1,S z+t),
       (E (l z.1,S z+t)).toNNReal-(E (l z.1,S z)).toNNReal)
  have hV (t : NNReal) : Measurable (fun z => V z t) := by
    have hx (u : NNReal) : Measurable (fun z : Omega × WithTop NNReal => E (x z.1,S z+u)) :=
      hE.comp ((hxm.comp measurable_fst).prodMk (hS.add measurable_const))
    have hy (u : NNReal) : Measurable (fun z : Omega × WithTop NNReal => E (d z.1,S z+u)) :=
      hE.comp ((hdm.comp measurable_fst).prodMk (hS.add measurable_const))
    have hz (u : NNReal) : Measurable (fun z : Omega × WithTop NNReal => (E (l z.1,S z+u)).toNNReal) :=
      measurable_real_toNNReal.comp (hE.comp ((hlm.comp measurable_fst).prodMk (hS.add measurable_const)))
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
    simpa only [Pi.sub_apply,add_zero] using ((hx t).sub (hx 0)).prodMk ((hy t).prodMk ((hz t).sub (hz 0)))
  have hPaths : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (x w) (Ici t) t) ∧
      (∀ t, d w t = drawdown X t w) ∧
      (∀ t, ContinuousWithinAt (d w) (Ici t) t) ∧
      Continuous (l w) := by
    filter_upwards [hX.2.2.2.2,hc] with w hw hl
    have hR (t : NNReal) := (hw t).1
    have hLeft (t : NNReal) : ∃ y : Real, Tendsto (x w) (nhdsWithin t (Iio t)) (nhds y) := by
      rcases (hw t).2 with h | h
      · subst t; exact ⟨X 0 w,by simp⟩
      · exact h
    have hDraw (t : NNReal) : d w t = drawdown X t w :=
      hDexact (x w) hR hLeft t
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (x w) hR hLeft t
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    have hM : Monotone (fun t => runningMaximum X t w) := by
      intro a b hab
      unfold runningMaximum
      apply csSup_le
      · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact le_csSup (hb b) ⟨v,⟨hv.1,hv.2.trans hab⟩,rfl⟩
    have hdom (u : NNReal) : X u w ≤ runningMaximum X u w :=
      le_csSup (hb u) ⟨u,⟨zero_le,le_rfl⟩,rfl⟩
    have hrepr (t : NNReal) : runningMaximum X t w = ⨆ u : Icc (0 : NNReal) t, X u.1 w := by
      unfold runningMaximum
      rw [Set.image_eq_range]
      rfl
    have hMr := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
      (x w) (fun t => runningMaximum X t w) hM hdom hrepr hR
    refine ⟨hR,hDraw,?_,NNReal.continuous_coe.comp hl⟩
    intro t
    rw [show d w = fun u => drawdown X u w by funext u; exact hDraw u]
    exact (hMr t).sub (hR t)
  have hExact : ∀ᵐ w ∂P, ∀ T : WithTop NNReal,
      V (w,T) = ShiftedLocalTimeTriple X L (fun _ => T) w := by
    filter_upwards [hPaths] with w hw T
    by_cases ht : T = ⊤
    · simp [V,ShiftedLocalTimeTriple,ht]
    · funext t
      simp only [V,ShiftedLocalTimeTriple,ht,if_false,S]
      rw [hEval _ hw.1,hEval _ hw.1,hEval _ hw.2.2.1,
        hEval _ (fun u => hw.2.2.2.continuousAt.continuousWithinAt),
        hEval _ (fun u => hw.2.2.2.continuousAt.continuousWithinAt)]
      simp [x,d,l,hw.2.1]
  refine ⟨V,hV,hExact,?_,?_⟩
  · filter_upwards [hExact,hX.2.1] with w hw hz
    rw [hw 0]
    funext t
    simp [ShiftedLocalTimeTriple,OriginalLocalTimeTriple,hz]
  · filter_upwards [hExact,hPaths,hc] with w he hw hl s t
    have hShift : ContinuousWithinAt (fun u : NNReal => u+t) (Ici s) s :=
      (continuous_id.add continuous_const).continuousAt.continuousWithinAt
    have hMaps : MapsTo (fun u : NNReal => u+t) (Ici s) (Ici (s+t)) :=
      fun u hu => add_le_add_left hu t
    have hx : ContinuousWithinAt (fun u : NNReal => x w (u+t)) (Ici s) s :=
      ContinuousWithinAt.comp (f := fun u : NNReal => u+t) (g := x w) (hw.1 (s+t)) hShift hMaps
    have hd : ContinuousWithinAt (fun u : NNReal => d w (u+t)) (Ici s) s :=
      ContinuousWithinAt.comp (f := fun u : NNReal => u+t) (g := d w) (hw.2.2.1 (s+t)) hShift hMaps
    have hla : Continuous (fun u : NNReal => L (u+t) w) :=
      hl.comp (continuous_id.add continuous_const)
    have hlc : ContinuousWithinAt (fun u : NNReal => L (u+t) w-L u w) (Ici s) s := by
      have heq : (fun u : NNReal => L (u+t) w-L u w) =
          fun u => ((L (u+t) w : Real)-(L u w : Real)).toNNReal := by
        funext u; rw [NNReal.sub_def]
      rw [heq]
      exact (continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp hla).sub (NNReal.continuous_coe.comp hl))).continuousAt.continuousWithinAt
    have heq : (fun u : NNReal => V (w,(u:WithTop NNReal)) t) =
        fun u => (x w (u+t)-x w u,d w (u+t),L (u+t) w-L u w) := by
      funext u
      rw [congrFun (he (u:WithTop NNReal)) t]
      unfold ShiftedLocalTimeTriple
      rw [if_neg (WithTop.coe_ne_top : (u : WithTop NNReal) ≠ ⊤)]
      simp only [WithTop.untopD_coe,x,hw.2.1]
    rw [heq]
    exact (hx.sub (hw.1 s)).prodMk (hd.prodMk hlc)
