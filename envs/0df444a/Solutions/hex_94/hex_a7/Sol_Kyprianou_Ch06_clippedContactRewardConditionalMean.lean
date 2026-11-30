-- Prove2me | solution 1 for Kyprianou.Ch06.clippedContactRewardConditionalMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:00:34.757641+00:00
-- url     : https://prove2.me/submissions/d18c4396-d5e3-4ccd-947a-49f6e5130369

import Theorems.hex_6a.hex_61.Thm_Kyprianou_Ch06_earlierStoppedClockEvaluationObservableVersion
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A clipped delayed-contact reward has a bounded observable version and
the stopped-event probability times the fresh mean as its conditional mean. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hreg : LocalTimeRegeneration P F X L)
    (T U : Omega → WithTop NNReal) (hT : IsStopTime F T) (hU : IsStopTime F U)
    (hcontact : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0)
    (d r : NNReal) (hTU : ∀ w, T w+(d:WithTop NNReal) ≤ U w)
    (delta : ℝ) (hdelta : 0 ≤ delta) :
    let G := InformationAtStop F T ⊓ m
    let H := InformationAtStop F U ⊓ m
    let a := ∫ w, min delta (L d w:ℝ) ∂P
    let C (w : Omega) := if T w ≤ (r:WithTop NNReal) then a else 0
    G ≤ H ∧ @Measurable Omega ℝ G inferInstance C ∧
    (∀ w, 0 ≤ C w ∧ C w ≤ delta) ∧
    ∃ Y : Omega → ℝ,
      @Measurable Omega ℝ H inferInstance Y ∧ (∀ w, 0 ≤ Y w ∧ Y w ≤ delta) ∧
      (Y =ᵐ[P] fun w => if T w ≤ (r:WithTop NNReal) then
        min delta ((L ((T w).untopD 0+d) w:ℝ)-(L ((T w).untopD 0) w:ℝ)) else 0) ∧
      P[Y | G] =ᵐ[P] C := by
  classical
  let G := InformationAtStop F T ⊓ m
  let H := InformationAtStop F U ⊓ m
  let _ : MeasurableSpace Omega := m
  let fresh (w : Omega) := min delta (L d w:ℝ)
  let a := ∫ w, fresh w ∂P
  let E : Set Omega := {w | T w ≤ (r:WithTop NNReal)}
  let C (w : Omega) := if T w ≤ (r:WithTop NNReal) then a else 0
  have hGm : G ≤ m := inf_le_right
  have hHm : H ≤ m := inf_le_right
  have hle (w : Omega) : T w ≤ U w := by
    have hh : T w ≤ T w + (d:WithTop NNReal) := le_add_of_nonneg_right
      (WithTop.coe_le_coe.mpr (show (0:NNReal) ≤ d from zero_le))
    exact hh.trans (hTU w)
  have hinfo : InformationAtStop F T ≤ InformationAtStop F U := by
    apply MeasurableSpace.generateFrom_le
    intro D hD
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    have he : D ∩ {w | U w ≤ (t:WithTop NNReal)} =
        (D ∩ {w | T w ≤ (t:WithTop NNReal)}) ∩ {w | U w ≤ (t:WithTop NNReal)} := by
      ext w
      change (w ∈ D ∧ U w ≤ (t:WithTop NNReal)) ↔
        (w ∈ D ∧ T w ≤ (t:WithTop NNReal)) ∧ U w ≤ (t:WithTop NNReal)
      exact ⟨fun h => ⟨⟨h.1,(hle w).trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
    exact (hD t).inter (hU t)
  have hGH : G ≤ H := inf_le_inf_right m hinfo
  have hE : @MeasurableSet Omega G E := by
    apply MeasurableSpace.measurableSet_inf.mpr
    refine ⟨?_,hF.2 r _ (hT r)⟩
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    have he : E ∩ {w | T w ≤ (t:WithTop NNReal)} =
        {w | T w ≤ ((min r t:NNReal):WithTop NNReal)} := by
      ext w
      change (T w ≤ (r:WithTop NNReal) ∧ T w ≤ (t:WithTop NNReal)) ↔
        T w ≤ ((min r t:NNReal):WithTop NNReal)
      rw [WithTop.coe_min,le_min_iff]
    rw [he]
    exact hF.1 (min_le_right r t) _ (hT (min r t))
  have hEm : @MeasurableSet Omega m E := hGm _ hE
  have hEH : @MeasurableSet Omega H E := hGH _ hE
  have hfresh : @Measurable Omega ℝ m inferInstance fresh :=
    measurable_const.min ((hA d).mono (hF.2 d) le_rfl).coe_nnreal_real
  have hfreshB (w : Omega) : 0 ≤ fresh w ∧ fresh w ≤ delta :=
    ⟨le_min hdelta (NNReal.coe_nonneg _),min_le_left _ _⟩
  have hfreshI : Integrable fresh P := by
    apply (integrable_const delta).mono' hfresh.aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hfreshB w).1]
      exact (hfreshB w).2
  have ha : 0 ≤ a ∧ a ≤ delta := by
    refine ⟨integral_nonneg fun w => (hfreshB w).1,?_⟩
    calc
      a ≤ ∫ _w : Omega, delta ∂P :=
        integral_mono hfreshI (integrable_const delta) (fun w => (hfreshB w).2)
      _ = delta := by simp
  have hCm : @Measurable Omega ℝ G inferInstance C :=
    Measurable.ite hE measurable_const measurable_const
  have hCB (w : Omega) : 0 ≤ C w ∧ C w ≤ delta := by
    by_cases hw : w ∈ E
    · have he : C w = a := if_pos hw
      rw [he]
      exact ha
    · have he : C w = 0 := if_neg hw
      rw [he]
      exact ⟨le_rfl,hdelta⟩
  let S (w : Omega) := T w+(d:WithTop NNReal)
  let FF : Filtration NNReal m := ⟨F,hF.1,hF.2⟩
  have hS : IsStopTime F S :=
    AvramDividend.Classical.nnreal_stopping_time_add_const
      (show IsStoppingTime FF T from hT) d
  have hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ Continuous (fun t => L t w) :=
    hpath.mono fun _ hw => ⟨hw.1,hw.2.1⟩
  obtain ⟨V0,hV0,hV0eq⟩ := earlierStoppedClockEvaluationObservableVersion P F hF L hA hp T U hT hU hle
  obtain ⟨V1,hV1,hV1eq⟩ := earlierStoppedClockEvaluationObservableVersion P F hF L hA hp S U hS hU hTU
  let Y (w : Omega) := if T w ≤ (r:WithTop NNReal) then
      min delta (max 0 ((V1 w:ℝ)-(V0 w:ℝ))) else 0
  have hYm : @Measurable Omega ℝ H inferInstance Y :=
    Measurable.ite hEH (measurable_const.min
      (measurable_const.max (hV1.coe_nnreal_real.sub hV0.coe_nnreal_real))) measurable_const
  have hYB (w : Omega) : 0 ≤ Y w ∧ Y w ≤ delta := by
    by_cases hw : w ∈ E
    · have he : Y w = min delta (max 0 ((V1 w:ℝ)-(V0 w:ℝ))) := if_pos hw
      rw [he]
      exact ⟨le_min hdelta (le_max_left _ _),min_le_left _ _⟩
    · have he : Y w = 0 := if_neg hw
      rw [he]
      exact ⟨le_rfl,hdelta⟩
  have hYeq : Y =ᵐ[P] fun w => if T w ≤ (r:WithTop NNReal) then
      min delta ((L ((T w).untopD 0+d) w:ℝ)-(L ((T w).untopD 0) w:ℝ)) else 0 := by
    filter_upwards [hV0eq,hV1eq,hpath] with w h0 h1 hw
    by_cases hEw : T w ≤ (r:WithTop NNReal)
    · have ht : T w ≠ ⊤ := ne_of_lt (hEw.trans_lt (WithTop.coe_lt_top r))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
      have hs : S w = ((u+d:NNReal):WithTop NNReal) := by
        unfold S
        rw [← hu,WithTop.coe_add]
      have hsfin : S w ≠ ⊤ := hs ▸ WithTop.coe_ne_top
      have h0' := h0 ht
      have h1' := h1 hsfin
      rw [← hu,WithTop.untopD_coe] at h0'
      rw [hs,WithTop.untopD_coe] at h1'
      change Y w = _
      dsimp only [Y]
      rw [if_pos hEw,h0',h1',if_pos hEw,← hu,WithTop.untopD_coe,
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hw.1 (le_add_of_nonneg_right zero_le))))]
    · dsimp only [Y]
      rw [if_neg hEw,if_neg hEw]
  have hYma : @Measurable Omega ℝ m inferInstance Y := hYm.mono hHm le_rfl
  have hCma : @Measurable Omega ℝ m inferInstance C := hCm.mono hGm le_rfl
  have hiY : Integrable Y P := by
    apply (integrable_const delta).mono' hYma.aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hYB w).1]
      exact (hYB w).2
  have hiC : Integrable C P := by
    apply (integrable_const delta).mono' hCma.aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hCB w).1]
      exact (hCB w).2
  have hInt (D : Set Omega) (hD : @MeasurableSet Omega G D) :
      (∫ w in D, C w ∂P) = ∫ w in D, Y w ∂P := by
    let K := D ∩ E
    have hKm : @MeasurableSet Omega m K := (hGm _ hD).inter hEm
    have hKi : @MeasurableSet Omega (InformationAtStop F T) K :=
      (MeasurableSpace.measurableSet_inf.mp (hD.inter hE)).1
    have hfin (w : Omega) (hw : w ∈ K) : T w ≠ ⊤ :=
      ne_of_lt (hw.2.trans_lt (WithTop.coe_lt_top r))
    let path := NNReal → ℝ × ℝ × NNReal
    let f (z : path) := min delta ((z d).2.2:ℝ)
    have hf : Measurable f := measurable_const.min ((measurable_pi_apply d).snd.snd.coe_nnreal_real)
    have hShiftEq : ∀ᵐ w ∂P, w ∈ K →
        Y w = f (ShiftedLocalTimeTriple X L T w) := by
      filter_upwards [hYeq,hpath] with w hy hpw
      intro hw
      have ht : T w ≠ ⊤ := hfin w hw
      change Y w = min delta (((ShiftedLocalTimeTriple X L T w d).2.2:NNReal):ℝ)
      rw [hy,if_pos (show T w ≤ (r:WithTop NNReal) from hw.2)]
      unfold ShiftedLocalTimeTriple
      rw [if_neg ht]
      dsimp only
      rw [NNReal.coe_sub (hpw.1 (le_add_of_nonneg_right zero_le))]
    have hOrigEq : ∀ᵐ w ∂P, fresh w = f (OriginalLocalTimeTriple X L w) := by
      filter_upwards [hpath] with w hw
      change min delta (L d w:ℝ) = min delta (((OriginalLocalTimeTriple X L w d).2.2:NNReal):ℝ)
      simp [OriginalLocalTimeTriple,hw.2.2]
    have hmap : Measure.map Y (P.restrict K) = P K • Measure.map fresh P := by
      ext B hB
      rw [Measure.map_apply hYma hB,Measure.smul_apply,Measure.map_apply hfresh hB,
        Measure.restrict_apply (hYma hB)]
      have he1 : (Y ⁻¹' B ∩ K : Set Omega) =ᵐ[P] {w | T w ≠ ⊤ ∧ w ∈ K ∧
          ShiftedLocalTimeTriple X L T w ∈ f ⁻¹' B} := by
        filter_upwards [hShiftEq] with w hw
        apply propext
        change (Y w ∈ B ∧ w ∈ K) ↔
          (T w ≠ ⊤ ∧ w ∈ K ∧ f (ShiftedLocalTimeTriple X L T w) ∈ B)
        constructor
        · rintro ⟨hy,hk⟩
          exact ⟨hfin w hk,hk,hw hk ▸ hy⟩
        · rintro ⟨_,hk,hy⟩
          exact ⟨(hw hk).symm ▸ hy,hk⟩
      have he2 : {w | T w ≠ ⊤ ∧ w ∈ K} = K := by
        ext w
        exact ⟨fun h => h.2,fun h => ⟨hfin w h,h⟩⟩
      have he3 : {w | OriginalLocalTimeTriple X L w ∈ f ⁻¹' B} =ᵐ[P] fresh ⁻¹' B := by
        filter_upwards [hOrigEq] with w hw
        apply propext
        change f (OriginalLocalTimeTriple X L w) ∈ B ↔ fresh w ∈ B
        rw [← hw]
      rw [measure_congr he1,hreg T hT hcontact K hKi (f ⁻¹' B) (hf hB),he2,measure_congr he3,smul_eq_mul]
    have hYint : (∫ w in K, Y w ∂P) = (P K).toReal*a := by
      calc
        _ = ∫ y : ℝ, y ∂Measure.map Y (P.restrict K) :=
          (integral_map hYma.aemeasurable measurable_id.aestronglyMeasurable).symm
        _ = _ := by
          rw [hmap,integral_smul_measure]
          have he := integral_map hfresh.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => x) (Measure.map fresh P) from measurable_id.aestronglyMeasurable)
          rw [he,smul_eq_mul]
    have hCint : (∫ w in K, C w ∂P) = (P K).toReal*a := by
      have he : (∫ w in K, C w ∂P) = ∫ _w in K, a ∂P := by
        apply setIntegral_congr_fun hKm
        intro w hw
        exact if_pos hw.2
      rw [he,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
    have hDma : @MeasurableSet Omega m D := hGm _ hD
    have hYmask : E.indicator Y = Y := by
      funext w
      by_cases he : w ∈ E
      · rw [indicator_of_mem he]
      · rw [indicator_of_notMem he]
        exact (if_neg he).symm
    have hCmask : E.indicator C = C := by
      funext w
      by_cases he : w ∈ E
      · rw [indicator_of_mem he]
      · rw [indicator_of_notMem he]
        exact (if_neg he).symm
    calc
      (∫ w in D, C w ∂P) = ∫ w in D, E.indicator C w ∂P := by rw [hCmask]
      _ = ∫ w in K, C w ∂P := by rw [integral_indicator hEm,Measure.restrict_restrict hEm,inter_comm]
      _ = ∫ w in K, Y w ∂P := hCint.trans hYint.symm
      _ = ∫ w in D, E.indicator Y w ∂P := by rw [integral_indicator hEm,Measure.restrict_restrict hEm,inter_comm]
      _ = _ := by rw [hYmask]
  have hcond : P[Y | G] =ᵐ[P] C :=
    (ae_eq_condExp_of_forall_setIntegral_eq hGm hiY
      (fun _ _ _ => hiC.integrableOn) (fun D hD _ => hInt D hD)
      hCm.stronglyMeasurable.aestronglyMeasurable).symm
  exact ⟨hGH,hCm,hCB,Y,hYm,hYB,hYeq,hcond⟩
