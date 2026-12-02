-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseMeshShiftedTripleRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:08:42.196213+00:00
-- url     : https://prove2.me/submissions/ada7c516-0923-491e-8571-291a638ef034

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Theorems.hex_c4.hex_16.Thm_Kyprianou_Ch06_WorkerC_rawObservationApproximationOfPositiveContactTail
import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
import Theorems.hex_7a.hex_6b.Thm_Kyprianou_Ch06_WorkerC3_eventualFiniteStoppingTimes
import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Mathlib


open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
namespace Kyprianou.Ch06.WorkerC
theorem inverseMeshStopMeasurable {Ω : Type} [MeasurableSpace Ω] (F : NNReal → MeasurableSpace Ω)
    (hf : IsFiltration F) (T : Ω → WithTop NNReal) (ht : IsStopTime F T) : Measurable T := by
  apply measurable_of_Iic
  intro z
  by_cases hz : z = ⊤
  · subst z
    simp
  · obtain ⟨t,he⟩ := WithTop.ne_top_iff_exists.mp hz
    rw [← he]
    exact hf.2 t _ (ht t)
theorem inverseMeshFiniteEvent {Ω : Type} [MeasurableSpace Ω] (F : NNReal → MeasurableSpace Ω)
    (hf : IsFiltration F) (T : Ω → WithTop NNReal) (ht : IsStopTime F T) (H : Set Ω)
    (hH : MeasurableSet[InformationAtStop F T] H) :
    MeasurableSet {w | w ∈ H ∧ T w ≠ ⊤} := by
  have hc := (stoppedInformationCharacterisation F T ht H).mp hH
  have he : {w | w ∈ H ∧ T w ≠ ⊤} =
      ⋃ k : ℕ, H ∩ {w | T w ≤ (k : WithTop NNReal)} := by
    ext w
    constructor
    · rintro ⟨hw,htw⟩
      obtain ⟨t,he⟩ := WithTop.ne_top_iff_exists.mp htw
      obtain ⟨k,hk⟩ := exists_nat_gt t
      refine mem_iUnion.mpr ⟨k,hw,?_⟩
      change T w ≤ (k : WithTop NNReal)
      rw [← he]
      exact WithTop.coe_le_coe.mpr hk.le
    · intro hw
      obtain ⟨k,hh,hk⟩ := mem_iUnion.mp hw
      refine ⟨hh,?_⟩
      intro htop
      change T w ≤ (k : WithTop NNReal) at hk
      rw [htop] at hk
      exact (not_le_of_gt (WithTop.coe_lt_top (k : NNReal))) hk
  rw [he]
  exact MeasurableSet.iUnion fun k => hf.2 k _ (hc k)
end Kyprianou.Ch06.WorkerC
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure NNReal) [SFinite μ] [NullSingletonClass μ] (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L A : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L) (hA : IsContinuousLocalTimeAtMaximum P F X A) (r : NNReal)
    (hTail : ∀ᵐ w ∂P, ∀ a : NNReal,
      inverseLocalTime (fun t v => L t v + A t v) r w < (a : WithTop NNReal) →
      0 < μ (MaximumContactTimes X w ∩
        Ioo ((inverseLocalTime (fun t v => L t v + A t v) r w).untopD 0) a)) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.1
    ∃ (T : Ω → WithTop NNReal) (V Z : Ω → NNReal → ℝ × ℝ × NNReal),
      IsStopTime G T ∧ (∀ᵐ w ∂P, T w = inverseLocalTime (fun t v => L t v + A t v) r w) ∧
      Measurable V ∧ Measurable Z ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → V w = ShiftedLocalTimeTriple X L T w) ∧
      (∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w) ∧
      ∀ H : Set Ω, MeasurableSet[InformationAtStop G T] H →
        (∀ B : Set (NNReal → ℝ × ℝ × NNReal), MeasurableSet B →
          P {w | (w ∈ H ∧ T w ≠ ⊤) ∧ ShiftedLocalTimeTriple X L T w ∈ B} =
            P {w | w ∈ H ∧ T w ≠ ⊤} * P {w | OriginalLocalTimeTriple X L w ∈ B}) ∧
        (P.restrict {w | w ∈ H ∧ T w ≠ ⊤}).map V =
          P {w | w ∈ H ∧ T w ≠ ⊤} • P.map Z := by
  classical
  let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.1
  obtain ⟨T,ht,hTE,_⟩ := WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
    P F X L A hX hL.1 hL hA r
  have hGF := WorkerC3.rawFiltrationRightEnvelope F hL.1
  have hPos : ∀ᵐ w ∂P, ∀ a : NNReal, T w < (a : WithTop NNReal) →
      0 < μ (MaximumContactTimes X w ∩ Ioo ((T w).untopD 0) a) := by
    filter_upwards [hTail,hTE] with w hw he
    simpa only [he] using hw
  obtain ⟨M,hM,hME⟩ := Kyprianou.Ch06.WorkerC.inverseMeshRunningMaximumMeasurableVersion P X hX
  obtain ⟨E,hE,hEE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let Xp (w : Ω) (t : NNReal) := X t w
  let Lp (w : Ω) (t : NNReal) := (L t w : ℝ)
  have hXp : Measurable Xp := measurable_pi_lambda _ hX.1
  have hLc (t : NNReal) : Measurable (L t) := (hL.2.1 t).mono (hL.1.2 t) le_rfl
  have hLp : Measurable Lp := measurable_pi_lambda _ fun t => measurable_coe_nnreal_real.comp (hLc t)
  let x (w : Ω) (t : NNReal) := E (Xp w,t)
  let m (w : Ω) (t : NNReal) := E (M w,t)
  let l (w : Ω) (t : NNReal) := (E (Lp w,t)).toNNReal
  have hGood : ∀ᵐ w ∂P, ∀ t, x w t = X t w ∧ m w t = runningMaximum X t w ∧ l w t = L t w := by
    filter_upwards [hX.2.2.2.2,hME,hL.2.2.1] with w hx hm hl t
    have em : E (M w,t) = runningMaximum X t w := by
      rw [hm.1]
      exact hEE _ hm.2 t
    have el : E (Lp w,t) = (L t w : ℝ) :=
      hEE _ (fun s => (NNReal.continuous_coe.comp hl.1).continuousWithinAt) t
    exact ⟨hEE _ (fun s => (hx s).1) t,em,by simp [l,el]⟩
  let W (S : Ω → WithTop NNReal) (w : Ω) (u : NNReal) :=
    let b := (S w).untopD 0
    (x w (b+u)-x w b, m w (b+u)-x w (b+u), l w (b+u)-l w b)
  let Z (w : Ω) (u : NNReal) := (X u w,M w u-X u w,L u w-L 0 w)
  have hWm (S : Ω → WithTop NNReal) (hS : Measurable S) (u : NNReal) : Measurable (fun w => W S w u) := by
    let b (w : Ω) := (S w).untopD 0
    have hb : Measurable b := (WithTop.measurable_untopD 0).comp hS
    have hx (k : Ω → NNReal) (hk : Measurable k) : Measurable (fun w => x w (k w)) := hE.comp (hXp.prodMk hk)
    have hm (k : Ω → NNReal) (hk : Measurable k) : Measurable (fun w => m w (k w)) := hE.comp (hM.prodMk hk)
    have hl (k : Ω → NNReal) (hk : Measurable k) : Measurable (fun w => l w (k w)) :=
      measurable_real_toNNReal.comp (hE.comp (hLp.prodMk hk))
    exact ((hx _ (hb.add_const u)).sub (hx _ hb)).prodMk
      (((hm _ (hb.add_const u)).sub (hx _ (hb.add_const u))).prodMk ((hl _ (hb.add_const u)).sub (hl _ hb)))
  have hZ (u : NNReal) : Measurable (fun w => Z w u) :=
    (hX.1 u).prodMk ((((measurable_pi_apply u).comp hM).sub (hX.1 u)).prodMk ((hLc u).sub (hLc 0)))
  have hWE : ∀ᵐ w ∂P, ∀ S : Ω → WithTop NNReal, S w ≠ ⊤ → W S w = ShiftedLocalTimeTriple X L S w := by
    filter_upwards [hGood] with w hw S hs
    funext u
    have ex := fun t => (hw t).1
    have em := fun t => (hw t).2.1
    have el := fun t => (hw t).2.2
    simp [W,ShiftedLocalTimeTriple,hs,drawdown,ex,em,el]
  have hZE : ∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w := by
    filter_upwards [hME] with w hw
    funext u
    simp [Z,OriginalLocalTimeTriple,drawdown,hw.1]
  have hVm := measurable_pi_lambda _ (hWm T (Kyprianou.Ch06.WorkerC.inverseMeshStopMeasurable G hGF.1 T ht))
  have hZm := measurable_pi_lambda Z hZ
  refine ⟨T,W T,Z,ht,hTE,hVm,hZm,hWE.mono (fun w hw => hw T),hZE,?_⟩
  intro H hH
  let K (t : NNReal) : Set Ω := {w | T w < (t : WithTop NNReal)}
  let B (t : NNReal) := H ∩ K t
  have hK (t : NNReal) : MeasurableSet[F t] (K t) := by
    simpa [K] using hGF.2.2.2 T ht univ MeasurableSet.univ t
  have hB (t : NNReal) : MeasurableSet[F t] (B t) := hGF.2.2.2 T ht H hH t
  have hKE (t : NNReal) : ∀ᵐ w ∂P, w ∈ K t ↔ T w < (t : WithTop NNReal) := Eventually.of_forall fun _ => Iff.rfl
  obtain ⟨R,hR,_,hContact,hStopped,hLim⟩ := Kyprianou.Ch06.WorkerC.rawObservationApproximationOfPositiveContactTail
    P μ F X L hX hL T K B hK hB hKE hPos
  let Alive : Set Ω := {w | w ∈ H ∧ T w ≠ ⊤}
  let D (n : ℕ) := {w | R n w ≠ ⊤ ∧ w ∈ B ((R n w).untopD 0)}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have hh := Kyprianou.Ch06.WorkerC.inverseMeshFiniteEvent F hL.1 (R n) (hR n) (D n) (hStopped n)
    have he : {w | w ∈ D n ∧ R n w ≠ ⊤} = D n := by
      ext w
      exact ⟨fun hw => hw.1,fun hw => ⟨hw,hw.1⟩⟩
    rwa [he] at hh
  have hAlive : MeasurableSet Alive := Kyprianou.Ch06.WorkerC.inverseMeshFiniteEvent G hGF.1 T ht H hH
  have hAllFin := WorkerC3.eventualFiniteStoppingTimes P T R
    (hLim.mono fun w hw => hw.2.1) (hLim.mono fun w hw => hw.2.2)
  have hLift (v : WithTop NNReal) (hv : v ≠ ⊤) : v = ↑(v.untopD 0) := by
    obtain ⟨a,he⟩ := WithTop.ne_top_iff_exists.mp hv
    rw [←he]
    rfl
  have hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ Alive := by
    filter_upwards [hLim,hAllFin] with w hw hfin
    filter_upwards [hfin] with n hn
    constructor
    · rintro ⟨hf,hh,_⟩
      exact ⟨hh,hn.mp hf⟩
    · rintro ⟨hh,htw⟩
      have hf := hn.mpr htw
      exact ⟨hf,hh,lt_of_lt_of_eq (hw.1 n hf) (hLift _ hf)⟩
  have hLimit : ∀ᵐ w ∂P, w ∈ Alive → ∀ u, Tendsto (fun n => W (R n) w u) atTop (𝓝 (W T w u)) := by
    filter_upwards [hLim,hAllFin,hGood,hX.2.2.2.2,hME,hL.2.2.1] with w hw hfin hv hx hm hl hwt u
    let b := (T w).untopD 0
    let s (n : ℕ) := (R n w).untopD 0
    have hs : Tendsto s atTop (𝓝 b) := (WithTop.tendsto_untopD 0 hwt.2).comp hw.2.2
    have hge : ∀ᶠ n in atTop, b ≤ s n := by
      filter_upwards [hfin] with n hn
      apply WithTop.coe_le_coe.mp
      change (↑((T w).untopD (0 : NNReal)) : WithTop NNReal) ≤ ↑((R n w).untopD (0 : NNReal))
      rw [←hLift _ hwt.2,←hLift _ (hn.mpr hwt.2)]
      exact hw.2.1 n
    have hsR : Tendsto s atTop (𝓝[Ici b] b) := tendsto_nhdsWithin_iff.mpr ⟨hs,hge⟩
    have hsu : Tendsto (fun n => s n+u) atTop (𝓝 (b+u)) := hs.add_const u
    have hsuR : Tendsto (fun n => s n+u) atTop (𝓝[Ici (b+u)] (b+u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsu,hge.mono fun n hn => add_le_add hn (le_refl u)⟩
    have hx0 := (hx b).1.tendsto.comp hsR
    have hxu := (hx (b+u)).1.tendsto.comp hsuR
    have hmu := (hm.2 (b+u)).tendsto.comp hsuR
    have hl0 := (hl.1.continuousAt (x := b)).tendsto.comp hs
    have hlu := (hl.1.continuousAt (x := b+u)).tendsto.comp hsu
    have hvect := (hxu.sub hx0).prodMk_nhds ((hmu.sub hxu).prodMk_nhds (hlu.sub hl0))
    have ex := fun t => (hv t).1
    have em := fun t => (hv t).2.1
    have el := fun t => (hv t).2.2
    simpa only [W,ex,em,el,Function.comp_def,b,s] using hvect
  have hLaw := Kyprianou.Ch06.WorkerC.localTimeRegenerationFromContactApproximation P F X L hL.2.2.2.2 R hR hContact D Alive hD
    hStopped (fun n w hw => hw.1) hAlive T (fun n => W (R n)) (W T) Z
    (fun n => hWm _ (Kyprianou.Ch06.WorkerC.inverseMeshStopMeasurable F hL.1 _ (hR n))) (hWm T (Kyprianou.Ch06.WorkerC.inverseMeshStopMeasurable G hGF.1 T ht)) hZ
    (fun n => hWE.mono fun w hw hd => hw (R n) hd.1)
    (hWE.mono fun w hw ha => hw T ha.2) hZE hEvents hLimit
  refine ⟨hLaw,?_⟩
  ext U hU
  rw [Measure.map_apply hVm hU,Measure.restrict_apply (hVm hU),Measure.smul_apply,Measure.map_apply hZm hU,smul_eq_mul]
  have he : (W T ⁻¹' U ∩ Alive : Set Ω) =ᵐ[P] {w | w ∈ Alive ∧ ShiftedLocalTimeTriple X L T w ∈ U} := by
    filter_upwards [hWE] with w hw
    change (W T w ∈ U ∧ w ∈ Alive) = (w ∈ Alive ∧ ShiftedLocalTimeTriple X L T w ∈ U)
    by_cases ha : w ∈ Alive
    · simp [ha,hw T ha.2]
    · simp [ha]
  have he' : Z ⁻¹' U =ᵐ[P] {w | OriginalLocalTimeTriple X L w ∈ U} := by
    filter_upwards [hZE] with w hw
    change (Z w ∈ U) = (OriginalLocalTimeTriple X L w ∈ U)
    rw [hw]
  exact (measure_congr he).trans ((hLaw U hU).trans (congrArg (fun p => P Alive * p) (measure_congr he').symm))
