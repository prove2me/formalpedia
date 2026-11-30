-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.negativeIrregularIffPositiveContactOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:40:12.167777+00:00
-- url     : https://prove2.me/submissions/add571ed-31b0-4c85-845a-46831f0af6cf

import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_16.hex_42.Thm_Kyprianou_Ch06_WorkerC_contactOccupationTonelli
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
import Theorems.hex_c7.hex_13.Thm_Kyprianou_Ch06_WorkerA_openRegularityZeroOppositeExtremumOccupation
import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Theorems.hex_bf.hex_2d.Thm_Kyprianou_Ch03_supInfDuality_of_dyadicPairLaws
import Theorems.hex_29.hex_8d.Thm_Kyprianou_Ch03_supInfDuality_dyadicPairLaw
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false


private theorem workerC_entrance_zero_iff_early {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real) :
    firstEntranceTime X 0 B w = 0 ↔
      ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B := by
  constructor
  · intro hz r hr
    by_contra! h
    have hl : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
      apply le_sInf
      rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht'
      exact h t ht ht' (by simpa only [zero_add] using hB)
    rw [hz] at hl
    exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hl)
  · intro h
    apply le_antisymm
    · by_contra! hb
      obtain ⟨v, hv, hvq⟩ := exists_between hb
      have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
      have hr : 0 < r := WithTop.coe_lt_coe.mp hv
      obtain ⟨t, ht, htr, hB⟩ := h r hr
      have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
    · exact bot_le



private theorem workerC_extrema_proxies {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ A B V : NNReal × Omega → Real,
      Measurable A ∧ Measurable B ∧ Measurable V ∧
      ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t →
        A (t,w) = runningMaximum X t w ∧
        B (t,w) = sInf ((fun u : NNReal => X u w) '' Icc 0 t) ∧
        V (t,w) = X t w := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨Z,hZm,hZe⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hY
  let F (n : Nat) (i : Fin (2^n+1)) (z : NNReal × Omega) :=
    Z ((i.val : NNReal) * (z.1 / ((2^n : Nat) : NNReal))) z.2
  have hF (n : Nat) (i : Fin (2^n+1)) : Measurable (F n i) :=
    hZm.comp (show Measurable (fun z : NNReal × Omega =>
      ((i.val : NNReal) * (z.1 / ((2^n : Nat) : NNReal)), z.2)) by fun_prop)
  let A (z : NNReal × Omega) := limsup (fun n => sSup (range (fun i => F n i z))) atTop
  let B (z : NNReal × Omega) := liminf (fun n => sInf (range (fun i => F n i z))) atTop
  refine ⟨A,B,fun z => Z z.1 z.2,Measurable.limsup (fun n => Measurable.iSup (hF n)),
    Measurable.liminf (fun n => Measurable.iInf (hF n)),hZm,?_⟩
  have hc := Kyprianou.Ch06.cadlagFromPathRegularity P X hX.2.2.2.2
  have hn := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  filter_upwards [hZe,hc,hn] with w hw hc hwN
  have hZX (t : NNReal) : Z t w = X t w := (hw t).trans (hwN t)
  intro t ht
  have hlim := Kyprianou.Ch03.supInfCadlagDyadicExtremaLimitsV1 (fun u => X u w) hc t ht
  refine ⟨?_,?_,hZX t⟩
  · simpa [A,F,hZX,runningMaximum,LevyExtrema.SBA.runSup] using hlim.1.limsup_eq
  · simpa [B,F,hZX] using hlim.2.liminf_eq


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hDual :
    ∀ t : NNReal, 0 < t →
      Measure.map (fun w =>
        (runningMaximum X t w, runningMaximum X t w - X t w)) P =
      Measure.map (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) P
    ) :
    IsIrregularFor P X 0 (Set.Iio 0) ↔
      (∃ t : NNReal, 0 < P {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))}) := by

  classical
  obtain ⟨C,hC,hCE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  let μ := Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))
  have hTon (T : NNReal) :
      0 < P {w | 0 < (∫ s in Icc (0 : NNReal) T,
        if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ)} ↔
        0 < (∫⁻ s, P {w | (s,w) ∈ C} ∂μ.restrict (Icc 0 T)) := by
    have he : {w | 0 < (∫ s in Icc (0 : NNReal) T,
          if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ)} =ᵐ[P]
        {w | 0 < (∫ s in Icc (0 : NNReal) T,
          if (s,w) ∈ C then (1 : Real) else 0 ∂μ)} := by
      filter_upwards [hCE] with w hw
      have hi : (∫ s in Icc (0 : NNReal) T,
          if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ) =
          ∫ s in Icc (0 : NNReal) T, if (s,w) ∈ C then (1 : Real) else 0 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun s => by simp only [hw s])
      apply propext
      change (0 < (∫ s in Icc (0 : NNReal) T,
        if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ)) ↔
        (0 < (∫ s in Icc (0 : NNReal) T,
          if (s,w) ∈ C then (1 : Real) else 0 ∂μ))
      rw [hi]
    rw [measure_congr he]
    exact Kyprianou.Ch06.WorkerC.contactOccupationTonelli P C hC T
  obtain ⟨A,B,V,hA,hB,hV,he⟩ := workerC_extrema_proxies P X hX
  have hContact (t : NNReal) (ht : 0 < t) :
      P {w | (t,w) ∈ C} = P {w | B (t,w) = 0} := by
    let f : Omega → Real × Real := fun w => (A (t,w), A (t,w) - V (t,w))
    let g : Omega → Real × Real := fun w => (V (t,w) - B (t,w), -B (t,w))
    have hAt : Measurable (fun w => A (t,w)) := hA.comp (measurable_const.prodMk measurable_id)
    have hBt : Measurable (fun w => B (t,w)) := hB.comp (measurable_const.prodMk measurable_id)
    have hVt : Measurable (fun w => V (t,w)) := hV.comp (measurable_const.prodMk measurable_id)
    have hf : Measurable f := hAt.prodMk (hAt.sub hVt)
    have hg : Measurable g := (hVt.sub hBt).prodMk hBt.neg
    have hfe : f =ᵐ[P] (fun w =>
        (runningMaximum X t w, runningMaximum X t w - X t w)) := by
      filter_upwards [he] with w hw
      obtain ⟨ha,hb,hv⟩ := hw t ht
      simp [f,ha,hv]
    have hge : g =ᵐ[P] (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) := by
      filter_upwards [he] with w hw
      obtain ⟨ha,hb,hv⟩ := hw t ht
      simp [g,hb,hv]
    have hfg := (Measure.map_congr hfe).trans ((hDual t ht).trans (Measure.map_congr hge).symm)
    let S : Set (Real × Real) := {z | z.2 = 0}
    have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd measurable_const
    have h := congrArg (fun m : Measure (Real × Real) => m S) hfg
    rw [Measure.map_apply hf hS, Measure.map_apply hg hS] at h
    have hfpre : f ⁻¹' S =ᵐ[P] {w | (t,w) ∈ C} := by
      filter_upwards [he,hCE] with w hw hc
      apply propext
      change A (t,w) - V (t,w) = 0 ↔ (t,w) ∈ C
      rw [(hw t ht).1, (hw t ht).2.2, sub_eq_zero, hc t]
      exact eq_comm
    have hgpre : g ⁻¹' S = {w | B (t,w) = 0} := by
      ext w
      simp [g,S]
    rw [measure_congr hfpre, hgpre] at h
    exact h
  constructor
  · intro hirr
    let D (n : Nat) : NNReal := 1 / ((n : NNReal) + 1)
    have hD (n : Nat) : 0 < D n := by dsimp [D]; positivity
    let G (n : Nat) : Set Omega := {w | ∀ s : NNReal, s ≤ D n → 0 ≤ X s w}
    have hG : ∃ n, P (G n) ≠ 0 := by
      by_contra! h
      have hAE : ∀ᵐ w ∂P, ∀ n, w ∉ G n := by
        rw [ae_all_iff]
        intro n
        rw [ae_iff]
        simpa only [not_not, Set.setOf_mem_eq] using h n
      have hentr : ∀ᵐ w ∂P, firstEntranceTime X 0 (Iio 0) w = 0 := by
        filter_upwards [hAE,hX.2.1] with w hw h0
        apply (workerC_entrance_zero_iff_early X w (Iio 0)).mpr
        intro r hr
        obtain ⟨n, hnr⟩ : ∃ n, D n < r := exists_nat_one_div_lt hr
        have hh := hw n
        change ¬ (∀ s : NNReal, s ≤ D n → 0 ≤ X s w) at hh
        push_neg at hh
        obtain ⟨s, hs, hneg⟩ := hh
        have hs0 : 0 < s := by
          by_contra! h
          have hz : s = 0 := le_antisymm h bot_le
          simp [hz,h0] at hneg
        exact ⟨s, hs0, hs.trans_lt hnr, hneg⟩
      have hfull : {w | firstEntranceTime X 0 (Iio 0) w = 0} =ᵐ[P] univ := by
        filter_upwards [hentr] with w hw
        apply propext
        change firstEntranceTime X 0 (Iio 0) w = 0 ↔ True
        simp only [hw]
      unfold IsIrregularFor at hirr
      rw [measure_congr hfull, measure_univ] at hirr
      exact one_ne_zero hirr
    obtain ⟨n, hnG⟩ := hG
    let T := D n
    refine ⟨T,(hTon T).mpr ?_⟩
    have hprob (t : NNReal) (ht : 0 < t) (htT : t ≤ T) :
        P (G n) ≤ P {w | (t,w) ∈ C} := by
      rw [hContact t ht]
      apply measure_mono_ae
      filter_upwards [he,hX.2.1] with w hw h0
      intro hg
      change B (t,w) = 0
      rw [(hw t ht).2.1]
      have hzero : (0 : Real) ∈ (fun u : NNReal => X u w) '' Icc 0 t :=
        ⟨0,⟨le_rfl,zero_le⟩,h0⟩
      have hbd : ∀ x ∈ (fun u : NNReal => X u w) '' Icc 0 t, 0 ≤ x := by
        rintro x ⟨u,hu,rfl⟩
        exact hg u (hu.2.trans htT)
      exact le_antisymm (csInf_le ⟨0,hbd⟩ hzero) (le_csInf ⟨0,hzero⟩ hbd)
    have htime : 0 < (μ.restrict (Icc 0 T)) (Ioc 0 T) := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Icc_self]
      dsimp [μ]
      rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
        Measure.restrict_apply (measurableSet_Ioc.preimage measurable_real_toNNReal)]
      have hs : Real.toNNReal ⁻¹' Ioc 0 T ∩ Ici (0 : Real) = Ioc 0 (T : Real) := by
        ext x
        simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioc,Set.mem_Ici]
        constructor
        · rintro ⟨⟨hx,hxt⟩,hx0⟩
          exact ⟨Real.toNNReal_pos.mp hx,Real.toNNReal_le_iff_le_coe.mp hxt⟩
        · rintro ⟨hx,hxt⟩
          exact ⟨⟨Real.toNNReal_pos.mpr hx,Real.toNNReal_le_iff_le_coe.mpr hxt⟩,hx.le⟩
      rw [hs,Real.volume_Ioc,sub_zero]
      exact ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr (hD n))
    have hm : Measurable (fun s => P {w | (s,w) ∈ C}) :=
      measurable_measure_prodMk_left (ν := P) hC
    rw [lintegral_pos_iff_support hm]
    apply htime.trans_le
    apply measure_mono
    intro t ht
    exact ne_of_gt ((pos_iff_ne_zero.mpr hnG).trans_le (hprob t ht.1 ht.2))
  · rintro ⟨T,hT⟩
    have hnot : ¬ IsRegularFor P X 0 (Iio 0) := by
      intro hr
      have hz := (Kyprianou.Ch06.WorkerA.openRegularityZeroOppositeExtremumOccupation P X hX).2 hr
      have hz' : ∀ᵐ w ∂P, (∫ s in Icc (0 : NNReal) T,
          if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ) = 0 := by
        filter_upwards [hz,hCE] with w hw hc
        have hm : Measurable (fun s : NNReal => if (s,w) ∈ C then (1 : ENNReal) else 0) :=
          Measurable.ite (hC.preimage (measurable_id.prodMk measurable_const))
            measurable_const measurable_const
        have hlin : (∫⁻ s, if (s,w) ∈ C then (1 : ENNReal) else 0 ∂μ) = 0 := by
          simpa only [hc] using hw
        have hAE := (lintegral_eq_zero_iff hm).mp hlin
        apply integral_eq_zero_of_ae
        filter_upwards [ae_mono Measure.restrict_le_self hAE] with s hs
        by_cases h : (s,w) ∈ C
        · simp [h] at hs
        · have hn : X s w ≠ runningMaximum X s w := fun hh => h ((hc s).mpr hh)
          simp [hn]
      have hnull : P {w | 0 < (∫ s in Icc (0 : NNReal) T,
          if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ)} = 0 := by
        apply measure_mono_null (t := {w | ¬ (∫ s in Icc (0 : NNReal) T,
          if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ) = 0})
        · intro w hw h; exact (ne_of_gt hw) h
        · exact ae_iff.mp hz'
      exact (ne_of_gt hT) hnull
    let Z : NNReal → Omega → Real := fun t w => -X t w
    have hZ := Kyprianou.Ch07.realLevyProcessNegation P X hX
    have hEq (w : Omega) : firstEntranceTime Z 0 (Ioi 0) w =
        firstEntranceTime X 0 (Iio 0) w := by
      unfold firstEntranceTime
      congr 2
      ext t
      simp [Z]
    have h01 := Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne P Z hZ
    simp only [hEq] at h01
    exact h01.resolve_right hnot
