-- Prove2me | solution 1 for stoppedPrefixFrozenConfigurationAgreementAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T07:24:08.32696+00:00
-- url     : https://prove2.me/submissions/ba5b7e49-8071-4edd-8625-75375334b2ba

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Filter
private theorem frozenPrefixMarkAgreementAtCutV8 {Ω : Type}
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (s t : NNReal) (hLt : s ≤ L t w)
    (hcut : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)) :
    ∀ r : NNReal, r ≤ s →
    indexedExcursionV2 X L r w =
      indexedExcursionV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) r w := by
  let Y := stoppedPrefixPathX X t
  let K := stoppedPrefixPathL L t
  have hK (u : NNReal) (hu : u ≤ t) : K u w = L u w := by
    simp [K,stoppedPrefixPathL,min_eq_left hu,tsub_eq_zero_of_le hu]
  have hY (u : NNReal) (hu : u ≤ t) : Y u w = X u w := by
    simp [Y,stoppedPrefixPathX,min_eq_left hu]
  have hmax (u : NNReal) (hu : u ≤ t) : runningMaximum Y u w = runningMaximum X u w := by
    unfold runningMaximum
    congr 1
    ext a
    constructor <;> rintro ⟨v,hv,rfl⟩
    · exact ⟨v,hv,(hY v (hv.2.trans hu)).symm⟩
    · exact ⟨v,hv,hY v (hv.2.trans hu)⟩
  have hBound (r : NNReal) (hr : r ≤ s) : excursionInverseClockV2 L r w ≤ (t : WithTop NNReal) := by
    refine le_trans ?_ hcut
    unfold excursionInverseClockV2
    apply le_sInf
    rintro _ ⟨u,hu,rfl⟩
    exact sInf_le ⟨u,hr.trans_lt hu,rfl⟩
  have hBoundK (r : NNReal) (hr : r ≤ s) : excursionInverseClockV2 K r w ≤ (t : WithTop NNReal) := by
    have hafter (u : NNReal) (hu : t < u) : excursionInverseClockV2 K r w ≤ (u : WithTop NNReal) := by
      apply sInf_le
      refine ⟨u,?_ ,rfl⟩
      change r < L (min u t) w + (u - t)
      rw [min_eq_right hu.le]
      exact (hr.trans hLt).trans_lt (lt_add_of_pos_right _ (tsub_pos_of_lt hu))
    have hfin := ne_top_of_le_ne_top WithTop.coe_ne_top (hafter (t+1) (by simp))
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hb,WithTop.coe_le_coe]
    by_contra! hn
    obtain ⟨u,hu,hb'⟩ := exists_between hn
    exact hb'.not_ge (WithTop.coe_le_coe.mp (hb ▸ hafter u hu))
  have hInv (r : NNReal) (hr : r ≤ s) : excursionInverseClockV2 L r w = excursionInverseClockV2 K r w := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      by_cases hut : u ≤ t
      · exact sInf_le ⟨u, by change r < L u w; rw [← hK u hut]; exact hu,rfl⟩
      · exact (hBound r hr).trans (WithTop.coe_le_coe.mpr (le_of_not_ge hut))
    · apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      by_cases hut : u ≤ t
      · exact sInf_le ⟨u, by change r < K u w; rw [hK u hut]; exact hu,rfl⟩
      · exact (hBoundK r hr).trans (WithTop.coe_le_coe.mpr (le_of_not_ge hut))
  intro r hr
  have hLeft : excursionInverseClockLeftV2 L r w = excursionInverseClockLeftV2 K r w := by
    unfold excursionInverseClockLeftV2
    congr 1
    congr 1
    ext a
    constructor <;> rintro ⟨u,hu,rfl⟩
    · exact ⟨u,hu,(hInv u (hu.le.trans hr)).symm⟩
    · exact ⟨u,hu,hInv u (hu.le.trans hr)⟩
  let a := excursionInverseClockLeftV2 K r w
  let b := excursionInverseClockV2 K r w
  change indexedExcursionV2 X L r w = indexedExcursionV2 Y K r w
  suffices he : indexedExcursionDataV2 X L r w = indexedExcursionDataV2 Y K r w by
    unfold indexedExcursionV2
    rw [he]
  let life := if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0 : NNReal) : WithTop NNReal)
  let path (Z : NNReal → Ω → ℝ) (q : NNReal) : ℝ :=
    if life ≠ ⊤ ∧ life.untopD 0 ≤ q then
      runningMaximum Z (b.untopD 0) w - runningMaximum Z (a.untopD 0) w
    else Z (a.untopD 0 + q) w - runningMaximum Z (a.untopD 0) w
  let pack (f : NNReal → ℝ) : Option ExcursionMarkDataV2 :=
    some (f,life,⨆ q : {q : NNReal // 0 < q ∧ (q : WithTop NNReal) < life},
      ENNReal.ofReal (-f q.1), if life = ⊤ then none else some (f (life.untopD 0)).toNNReal)
  unfold indexedExcursionDataV2
  dsimp only
  rw [hInv r hr,hLeft]
  change (if a < b then pack (path X) else none) = (if a < b then pack (path Y) else none)
  by_cases hab : a < b
  · rw [if_pos hab,if_pos hab]
    congr 1
    funext q
    have hbfin := ne_top_of_le_ne_top WithTop.coe_ne_top (hBoundK r hr)
    obtain ⟨bv,hbv⟩ := WithTop.ne_top_iff_exists.mp hbfin
    obtain ⟨av,hav⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    have habv : av < bv := WithTop.coe_lt_coe.mp (hav ▸ hbv ▸ hab)
    have hbt : bv ≤ t := WithTop.coe_le_coe.mp (hbv ▸ hBoundK r hr)
    have hat : av ≤ t := habv.le.trans hbt
    change (bv : WithTop NNReal) = b at hbv
    change (av : WithTop NNReal) = a at hav
    have hLife : life = ((bv-av : NNReal) : WithTop NNReal) := by
      simp only [life, ← hbv, ← hav, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
    unfold path
    rw [← hav,← hbv,WithTop.untopD_coe,WithTop.untopD_coe,hLife,WithTop.untopD_coe,
      hmax av hat,hmax bv hbt]
    by_cases hq : bv-av ≤ q
    · have hp : (((bv-av : NNReal) : WithTop NNReal) ≠ ⊤ ∧ bv-av ≤ q) :=
        ⟨WithTop.coe_ne_top,hq⟩
      simp only [if_pos hp]
    · have he : av+q ≤ t := by
        have hz : av+q ≤ bv := by
          rw [add_comm]
          exact (le_tsub_iff_right habv.le).mp (le_of_not_ge hq)
        exact hz.trans hbt
      simp only [WithTop.coe_ne_top, not_false_eq_true, true_and, hq, if_false, hY _ he]
  · rw [if_neg hab,if_neg hab]

private theorem frozenPrefixConfigurationAgreementAtCutV8 {Ω : Type}
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (s t : NNReal) (hLt : s ≤ L t w)
    (hlive : (s : WithTop NNReal) < totalLocalTimeV2 L w)
    (hcut : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)) :
    (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} =
    (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t)
      (stoppedPrefixPathL L t) w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
  classical
  let E := NNReal × ExcursionMarkV2
  let U := totalLocalTimeV2 L w
  let K := stoppedPrefixPathL L t
  let Y := stoppedPrefixPathX X t
  let V := totalLocalTimeV2 K w
  have hV : (s : WithTop NNReal) < V := by
    have hu : s < K (t+1) w := by
      change s < L (min (t+1) t) w + (t+1-t)
      rw [min_eq_right (by simp),add_tsub_cancel_left]
      exact hLt.trans_lt (by simp)
    exact (WithTop.coe_lt_coe.mpr hu).trans_le (le_iSup (fun u => (K u w : WithTop NNReal)) _)
  let A : Set E := {z | 0 < z.1 ∧ (z.1 : WithTop NNReal) < U ∧
    indexedExcursionV2 X L z.1 w = some z.2}
  let B : Set E := {z | 0 < z.1 ∧ (z.1 : WithTop NNReal) < V ∧
    indexedExcursionV2 Y K z.1 w = some z.2}
  let R : Set E := {a | a.1 ≤ s}
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hAB (a : E) (ha : a ∈ R) : a ∈ A ↔ a ∈ B := by
    change a.1 ≤ s at ha
    have haU : (a.1 : WithTop NNReal) < U := (WithTop.coe_le_coe.mpr ha).trans_lt hlive
    have haV := (WithTop.coe_le_coe.mpr ha).trans_lt hV
    change (0 < a.1 ∧ (a.1 : WithTop NNReal) < U ∧ indexedExcursionV2 X L a.1 w = some a.2) ↔ _
    change _ ↔ (0 < a.1 ∧ (a.1 : WithTop NNReal) < V ∧ indexedExcursionV2 Y K a.1 w = some a.2)
    rw [show indexedExcursionV2 X L a.1 w = indexedExcursionV2 Y K a.1 w from
      frozenPrefixMarkAgreementAtCutV8 X L w s t hLt hcut a.1 ha]
    simp only [haU,haV,true_and]
  let e : {a : A // a.val ∈ R} ≃ {b : B // b.val ∈ R} := {
    toFun a := ⟨⟨a.val.val,(hAB _ a.property).mp a.val.property⟩,a.property⟩
    invFun b := ⟨⟨b.val.val,(hAB _ b.property).mpr b.val.property⟩,b.property⟩
    left_inv a := rfl
    right_inv b := rfl }
  ext D hD
  change ((Measure.sum (fun a : A => Measure.dirac a.val)).restrict R) D =
    ((Measure.sum (fun a : B => Measure.dirac a.val)).restrict R) D
  rw [Measure.restrict_apply hD,Measure.restrict_apply hD,Measure.sum_apply _ (hD.inter hR),
    Measure.sum_apply _ (hD.inter hR)]
  have step (z : E) : Measure.dirac z (D ∩ R) =
      if z ∈ R then Measure.dirac z D else 0 := by
    rw [Measure.dirac_apply' _ (hD.inter hR), Measure.dirac_apply' _ hD]
    by_cases hz : z ∈ R <;> by_cases hd : z ∈ D <;> simp [hz,hd]
  simp_rw [step]
  change (∑' a : A, {z : A | z.val ∈ R}.indicator (fun a => Measure.dirac a.val D) a) =
    (∑' b : B, {z : B | z.val ∈ R}.indicator (fun b => Measure.dirac b.val D) b)
  rw [← tsum_subtype,← tsum_subtype]
  exact (e.tsum_eq (fun b : {b : B // b.val ∈ R} => Measure.dirac b.val.val D))


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s t : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    P ((({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)})) ∪
      (({w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}))) = 0 := by
  have hAgree : ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≤ (t : WithTop NNReal) →
      (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} =
      (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    filter_upwards [hLocal.2.2.2.1] with w hw hcut
    have hLt : s ≤ L t w := by
      by_contra! hn
      have hp := (hw.1 t).preimage_mem_nhdsWithin (Iio_mem_nhds hn)
      obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
      obtain ⟨r,htr,hvr⟩ := exists_Ico_subset_of_mem_nhds hV ⟨t+1, by simp⟩
      obtain ⟨v,htv,hvr'⟩ := exists_between htr
      have hv : L v w < s := hsub ⟨hvr ⟨htv.le,hvr'⟩,htv.le⟩
      have hn : (v : WithTop NNReal) ≤ excursionInverseClockV2 L s w := by
        apply le_sInf
        rintro _ ⟨u,hu,rfl⟩
        refine WithTop.coe_le_coe.mpr ?_
        by_contra! h
        exact (not_lt_of_ge ((hw.2.1 h.le).trans hv.le)) hu
      exact htv.not_ge (WithTop.coe_le_coe.mp (hn.trans hcut))
    have hf : excursionInverseClockV2 L s w ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hcut
    have hlive : (s : WithTop NNReal) < totalLocalTimeV2 L w := by
      by_contra! hn
      have he : {u : NNReal | s < L u w} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hle := le_iSup (fun u => (L u w : WithTop NNReal)) u
        exact (not_lt_of_ge (WithTop.coe_le_coe.mp (hle.trans hn))) hu
      exact hf (by unfold excursionInverseClockV2; rw [he, Set.image_empty, sInf_empty])
    exact frozenPrefixConfigurationAgreementAtCutV8 X L w s t hLt hlive hcut
  apply measure_mono_null _ (ae_iff.mp hAgree)
  intro w hw hh
  rcases hw with ⟨hL,hnR⟩ | ⟨hR,hnL⟩
  · apply hnR
    refine ⟨?_,hL.2⟩
    have hm := hL.1
    change (preterminalExcursionConfigurationV2 X L w).restrict {a | a.1 ≤ s} ∈ A at hm
    rw [hh hL.2] at hm
    exact hm
  · apply hnL
    refine ⟨?_,hR.2⟩
    have hm := hR.1
    change (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t)
      (stoppedPrefixPathL L t) w).restrict {a | a.1 ≤ s} ∈ A at hm
    rw [← hh hR.2] at hm
    exact hm

