-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:53:05.234317+00:00
-- url     : https://prove2.me/submissions/0c3a4d26-148e-404f-83f3-d5b62e18315a

import Theorems.hex_d7.hex_cc.Thm_Kyprianou_Ch06_WorkerC_continuousInverseOccupationSlopeAtAELevels
import Theorems.hex_68.hex_12.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegeneration
import Theorems.hex_de.hex_99.Thm_Kyprianou_Ch06_WorkerC_monotoneHarmonicSlope
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

set_option maxHeartbeats 2000000 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))
    (hSurv : ∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) :
    ∀ᵐ omega ∂P, Tendsto (fun t : NNReal =>
      (inverseLocalTime L t omega).untopD 0 / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  classical
  let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
  let q (n : Nat) : NNReal := 1/((n : NNReal)+1)
  have hq0 (n : Nat) : 0 < q n := by positivity
  have hq : Tendsto q atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hqR : Tendsto (fun n => (q n : Real)) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mpr hq,
      Eventually.of_forall (fun n => by exact_mod_cast hq0 n)⟩
  have hLm : ∀ t, Measurable (L t) := fun t =>
    (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  obtain ⟨G,hG,hGval⟩ := Kyprianou.Ch06.WorkerC.measurableInverseJoint L hLm
  have hEq : ∀ᵐ w ∂P, ∀ r, G (r,w) = inverseLocalTime L r w := by
    filter_upwards [hL.2.2.2.1] with w hw
    exact hGval w hw.2.1
  let V (z : Real × Omega) (n : Nat) :=
    (G (z.1.toNNReal+q n,z.2)).untopD 0-(G (z.1.toNNReal,z.2)).untopD 0
  let B : Set (Nat → NNReal) := {z | ¬ Tendsto (fun n => z n/q n) atTop (nhds a)}
  have hB : MeasurableSet B := by
    exact (measurableSet_tendsto (l := atTop) (f := fun n : Nat => fun z : Nat → NNReal => z n/q n)
      (nhds a) (fun n => by fun_prop)).compl
  let E : Set (Real × Omega) := {z | 0 < z.1 ∧ G (z.1.toNNReal,z.2) ≠ ⊤ ∧ V z ∈ B}
  have hG0 : Measurable (fun z : Real × Omega => G (z.1.toNNReal,z.2)) :=
    hG.comp (show Measurable (fun z : Real × Omega => (z.1.toNNReal,z.2)) by fun_prop)
  have hGq (n : Nat) : Measurable (fun z : Real × Omega => G (z.1.toNNReal+q n,z.2)) :=
    hG.comp (show Measurable (fun z : Real × Omega => (z.1.toNNReal+q n,z.2)) by fun_prop)
  have hV : Measurable V := measurable_pi_lambda _ fun n =>
    ((WithTop.measurable_untopD 0).comp (hGq n)).sub
      ((WithTop.measurable_untopD 0).comp hG0)
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_eq_fun hG0 measurable_const).compl.inter (hV hB))
  obtain ⟨C,hC,hCE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  let d := TopologicalSpace.denseSeq NNReal
  have hd : Dense (range d) := TopologicalSpace.denseRange_denseSeq NNReal
  have hpath : ∀ᵐ w ∂P, ∀ᵐ x ∂(volume : Measure Real), (x,w) ∉ E := by
    filter_upwards [hEq,hCE,hContinuous,hOccupation,hL.2.2.2.1,hX.2.2.2.2] with w hEqw hCEw hc ho hl hx
    have hb (t : NNReal) : BddAbove ((fun u : NNReal => X u w) '' Icc 0 t) := by
      have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with hh | hh
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact hh) t
      obtain ⟨b,hb⟩ := hh
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hCm : MeasurableSet (MaximumContactTimes X w) := by
      have he : MaximumContactTimes X w = (fun t : NNReal => (t,w)) ⁻¹' C := by
        ext t
        exact (hCEw t).symm
      rw [he]
      exact hC.preimage (measurable_id.prodMk measurable_const)
    have hLevels (n : Nat) : ∀ᵐ x ∂(volume : Measure Real),
        inverseLocalTime L (d n) w ≠ ⊤ → 0 < x → x < (d n : Real) →
        Tendsto (fun h : Real =>
          ((R (x+h).toNNReal w : Real)-(R x.toNNReal w : Real))/h)
          (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
      by_cases hfin : inverseLocalTime L (d n) w ≠ ⊤
      · filter_upwards [Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlopeAtAELevels
          X L w a (d n) (fun t => (hx t).1) hb hCm hl.2.1 hc.1 hc.2 hl.2.2 hfin ho] with x hh
        exact fun _ => hh
      · exact Eventually.of_forall fun x h => (hfin h).elim
    filter_upwards [ae_all_iff.mpr hLevels] with x hxlevel
    intro he
    obtain ⟨hx0,hfin,hBad⟩ := he
    change 0 < x at hx0
    change G (x.toNNReal,w) ≠ ⊤ at hfin
    rw [hEqw] at hfin
    have hcross : ∃ t : NNReal, x.toNNReal < L t w := by
      rw [← (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2] at hfin
      by_contra! hn
      exact (not_le_of_gt hfin) (sSup_le (by
        rintro _ ⟨t,_,rfl⟩
        exact WithTop.coe_le_coe.mpr (hn t)))
    obtain ⟨t,ht⟩ := hcross
    obtain ⟨u,⟨n,rfl⟩,hu⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht)
    have hdn : inverseLocalTime L (d n) w ≠ ⊤ := by
      have hle : inverseLocalTime L (d n) w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t,hu.2,rfl⟩
      exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hle
    have hxn : x < (d n : Real) := by
      rw [← Real.coe_toNNReal x hx0.le]
      exact_mod_cast hu.1
    have hlim := (hxlevel n hdn hx0 hxn).comp hqR
    have hEqRatio : ∀ᶠ k : Nat in atTop,
        ((V (x,w) k/q k : NNReal) : Real) =
          ((R (x+(q k : Real)).toNNReal w : Real)-(R x.toNNReal w : Real))/(q k : Real) := by
      have hsmall : ∀ᶠ k : Nat in atTop, q k < d n-x.toNNReal :=
        hq.eventually (gt_mem_nhds (tsub_pos_of_lt hu.1))
      filter_upwards [hsmall] with k hk
      have hle : x.toNNReal+q k ≤ d n := by
        exact (by simpa [add_comm] using (lt_tsub_iff_right.mp hk).le)
      have hEqadd : (x+(q k : Real)).toNNReal = x.toNNReal+q k := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (by positivity),NNReal.coe_add,Real.coe_toNNReal _ hx0.le]
      have hmono := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
      have hfin' : inverseLocalTime L (x.toNNReal+q k) w ≠ ⊤ :=
        ne_top_of_le_ne_top hdn (hmono hle)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hfin
      obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp hfin'
      have hh := hmono (show x.toNNReal ≤ x.toNNReal+q k from le_self_add)
      change inverseLocalTime L x.toNNReal w ≤ inverseLocalTime L (x.toNNReal+q k) w at hh
      rw [← hv,← hz] at hh
      have hvz := WithTop.coe_le_coe.mp hh
      change (((((G (x.toNNReal+q k,w)).untopD 0-(G (x.toNNReal,w)).untopD 0)/q k : NNReal) : Real)) = _
      rw [hEqadd,hEqw,hEqw,← hv,← hz,WithTop.untopD_coe,WithTop.untopD_coe,
        NNReal.coe_div,NNReal.coe_sub hvz]
      simp only [R,← hv,← hz,WithTop.untopD_coe]
    have hgood : Tendsto (fun k => V (x,w) k/q k) atTop (nhds a) :=
      NNReal.tendsto_coe.mp (hlim.congr' (hEqRatio.mono fun _ h => h.symm))
    exact hBad hgood
  have hflip : ∀ᵐ x ∂(volume : Measure Real), ∀ᵐ w ∂P, (x,w) ∉ E :=
    (Measure.ae_ae_comm hE.compl).mpr hpath
  have hPositive : ∃ t : NNReal, 0 < t ∧ 0 < P {w | inverseLocalTime L t w ≠ ⊤} := by
    let S (n : Nat) := {w | inverseLocalTime L (q n) w ≠ ⊤}
    have hAll : ∀ᵐ w ∂P, w ∈ ⋃ n, S n := by
      filter_upwards [hSurv] with w hw
      obtain ⟨delta,hdelta,hd⟩ := hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hdelta
      exact mem_iUnion.mpr ⟨n,hd _ hn⟩
    by_contra! h
    have hzero (n : Nat) : P (S n) = 0 :=
      le_antisymm (h (q n) (hq0 n)) bot_le
    have hh := measure_iUnion_null hzero
    have hfull : P (⋃ n, S n) = 1 := by
      rw [← measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [hAll] with w hw
      exact propext (iff_true_intro hw)
    rw [hh] at hfull
    exact zero_ne_one hfull
  obtain ⟨t,ht,hpt⟩ := hPositive
  have hex : ∃ x ∈ Ioo (0 : Real) (t : Real), ∀ᵐ w ∂P, (x,w) ∉ E := by
    by_contra! h
    have hn : volume (Ioo (0 : Real) (t : Real)) = 0 :=
      measure_mono_null (fun x hx => h x hx) (ae_iff.mp hflip)
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hn
    exact (not_le_of_gt (by exact_mod_cast ht : 0 < (t : Real))) hn
  obtain ⟨x,hx,hgood⟩ := hex
  let s := x.toNNReal
  have hs : s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hx.2.le
  have hSpos : 0 < P {w | inverseLocalTime L s w ≠ ⊤} := by
    apply hpt.trans_le
    apply measure_mono
    intro w hw he
    exact hw (top_unique (he ▸ (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hs))
  have hzero : P {w | inverseLocalTime L s w ≠ ⊤ ∧ (fun n => R (s+q n) w-R s w) ∈ B} = 0 := by
    have hnull : ∀ᵐ w ∂P, ¬ (inverseLocalTime L s w ≠ ⊤ ∧
        (fun n => R (s+q n) w-R s w) ∈ B) := by
      filter_upwards [hgood,hEq] with w hw he
      intro hbad
      apply hw
      change 0 < x ∧ G (s,w) ≠ ⊤ ∧ V (x,w) ∈ B
      refine ⟨hx.1,by rw [he]; exact hbad.1,?_⟩
      have heq : V (x,w) = fun n => R (s+q n) w-R s w := by
        funext n
        simp only [V,s,he,R]
      rw [heq]
      exact hbad.2
    simpa only [not_not] using ae_iff.mp hnull
  have hreg := Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegeneration
    P F X L hX hL hComplete hContinuous s q B hB
  change P {w | inverseLocalTime L s w ≠ ⊤ ∧ (fun n => R (s+q n) w-R s w) ∈ B} =
    P {w | inverseLocalTime L s w ≠ ⊤} * P {w | (fun n => R (q n) w) ∈ B} at hreg
  rw [hzero] at hreg
  have hBad0 := (mul_eq_zero.mp hreg.symm).resolve_left (ne_of_gt hSpos)
  have hGood0 : ∀ᵐ w ∂P, Tendsto (fun n => R (q n) w/q n) atTop (nhds a) := by
    filter_upwards [ae_iff.mpr hBad0] with w hw
    exact hw
  filter_upwards [hSurv,hGood0] with w hw hh
  obtain ⟨delta,hd,hfin⟩ := hw
  apply Kyprianou.Ch06.WorkerC.monotoneHarmonicSlope (fun r => R r w) a delta hd _ hh
  intro u hu v hv huv
  obtain ⟨y,hy⟩ := WithTop.ne_top_iff_exists.mp (hfin u hu)
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (hfin v hv)
  have he := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 huv
  change inverseLocalTime L u w ≤ inverseLocalTime L v w at he
  rw [← hy,← hz] at he
  dsimp [R]
  rw [← hy,← hz,WithTop.untopD_coe,WithTop.untopD_coe]
  exact WithTop.coe_le_coe.mp he
