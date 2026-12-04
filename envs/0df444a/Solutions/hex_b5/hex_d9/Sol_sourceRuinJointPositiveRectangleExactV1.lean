-- Prove2me | solution 1 for sourceRuinJointPositiveRectangleExactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:10:37.150141+00:00
-- url     : https://prove2.me/submissions/16373ba3-fc60-494b-a0a4-c84cb40a00a2

import Theorems.hex_c1.hex_0a.Thm_reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
import Theorems.hex_9d.hex_22.Thm_positiveMeanHalflineKilledOccupationAboveStartV1
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4a.hex_ad.Thm_Kyprianou_Ch08_StageB_p2m88_halfline_occupation_set_identity
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Tactic.Linarith
import Theorems.hex_57.hex_92.Thm_quintupleJumpLawAsPrePassageOccupationV1
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open MeasureTheory Set Filter
open scoped ENNReal
open Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open MeasureTheory Set Filter Kyprianou.Ch08
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
open Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1))) :
    ∀ x a z : ℝ, 0 < x → 0 < a → 0 < z →
      (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
        a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
        z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w}).toReal =
      ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
        |∫ w, X 1 w ∂P|) * ∫ y : ℝ in Ioi (x+a+z), (Pi (Ioi y)).toReal := by
  classical
  have unkilledPassageFiniteIffPositiveTimeExceedanceV1
      {W : Type} (X : NNReal → W → Real) (x : Real) (w : W) :
      Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ↔
      ∃ t : NNReal, 0 < t ∧ x < X t w := by
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
    constructor
    · intro h
      by_contra! hn
      have he : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w} = ∅ := by
        ext t
        simp only [mem_setOf_eq,notMem_empty,iff_false]
        intro ht
        exact (not_lt_of_ge (hn t ht.1)) ht.2.2
      rw [he,image_empty,sInf_empty] at h
      exact h rfl
    · rintro ⟨t,ht,hxt⟩
      have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (t : WithTop NNReal) :=
        sInf_le (mem_image_of_mem _ ⟨ht,WithTop.coe_lt_top _,hxt⟩)
      exact (hle.trans_lt (WithTop.coe_lt_top _)).ne

  have exercise73AllTimeSupremumObservableV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
      ∃ V : Omega → ENNReal, AEMeasurable V P ∧
        (∀ᵐ w ∂P, (∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
          (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
          (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w)))) := by
    let V (w : Omega) : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (runningMaximum X (n:NNReal) w)
    have hm (n : ℕ) : AEMeasurable (fun w => runningMaximum X (n:NNReal) w) P :=
      Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX (fun _ => (n:NNReal)) aemeasurable_const
    refine ⟨V,AEMeasurable.iSup (fun n => (hm n).ennreal_ofReal),?_⟩
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw
    let f : NNReal → ℝ := fun t => X t w
    have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
    have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
      rcases (hw t).2 with e | h
      · subst t
        exact ⟨0,by simp⟩
      · exact h
    have hb (t : NNReal) : BddAbove (f '' Icc 0 t) := by
      obtain ⟨B,hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨B,?_⟩
      rintro y ⟨a,ha,rfl⟩
      exact hB ⟨⟨a,ha⟩,rfl⟩
    have hrng : (range f).Nonempty := ⟨f 0,⟨0,rfl⟩⟩
    have htail (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w := by
      change ENNReal.ofReal x < ⨆ n : ℕ, ENNReal.ofReal (sSup (f '' Icc 0 (n:NNReal))) ↔ _
      rw [lt_iSup_iff]
      constructor
      · rintro ⟨n,hn⟩
        have hn' : x < sSup (f '' Icc 0 (n:NNReal)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mp hn
        obtain ⟨y,⟨t,_,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (show (f '' Icc 0 (n:NNReal)).Nonempty from
          ⟨f 0,⟨0,⟨le_rfl,(by positivity)⟩,rfl⟩⟩) hn'
        exact ⟨t,hy⟩
      · rintro ⟨t,ht⟩
        obtain ⟨n,hn⟩ := exists_nat_ge t
        refine ⟨n,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mpr ?_⟩
        exact ht.trans_le (le_csSup (hb n) ⟨t,⟨(by positivity),hn⟩,rfl⟩)
    have hfin : V w ≠ ⊤ ↔ BddAbove (range f) := by
      constructor
      · intro h
        refine ⟨(V w).toReal,?_⟩
        rintro _ ⟨t,rfl⟩
        change f t ≤ (V w).toReal
        by_contra! hn
        have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
        rw [ENNReal.ofReal_toReal h] at e
        exact lt_irrefl _ e
      · rintro ⟨x,hx⟩
        have hx0 : 0 ≤ x := by simpa [f,hz] using hx (mem_range_self (0:NNReal))
        have hle : V w ≤ ENNReal.ofReal x := by
          by_contra! hn
          obtain ⟨t,ht⟩ := (htail x hx0).mp hn
          exact (not_lt_of_ge (hx (mem_range_self t))) ht
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨htail,hfin,?_⟩
    intro h
    have hB := hfin.mp h
    have hnon : 0 ≤ sSup (range f) := by simpa [f,hz] using le_csSup hB (mem_range_self (0:NNReal))
    apply le_antisymm
    · by_contra! hn
      have hlt : ENNReal.ofReal (sSup (range f)) < V w := by
        rw [← ENNReal.ofReal_toReal h]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnon).mpr hn
      obtain ⟨t,ht⟩ := (htail _ hnon).mp hlt
      exact (not_lt_of_ge (le_csSup hB (mem_range_self t))) ht
    · apply csSup_le hrng
      rintro _ ⟨t,rfl⟩
      by_contra! hn
      have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
      rw [ENNReal.ofReal_toReal h] at e
      exact lt_irrefl _ e

  have downExpectationAtZeroEqualsReflectedRuinProbabilityV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (hY : ∀ᵐ w ∂P, ∀ t, Y t w = -X t w) (x : ℝ) (hx : 0 < x) :
      downExpectation P Y 0 x =
        (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal := by
    classical
    let E := {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}
    obtain ⟨V,hV,hObs⟩ := exercise73AllTimeSupremumObservableV1 P X hX
    let S := (hV.mk V) ⁻¹' Ioi (ENNReal.ofReal x)
    have hS : MeasurableSet S := hV.measurable_mk measurableSet_Ioi
    have hES : E =ᵐ[P] S := by
      filter_upwards [hObs,hV.ae_eq_mk,hX.2.1] with w hw he hz
      apply propext
      change Kyprianou.Ch05.PassageFinite X _ x w ↔ ENNReal.ofReal x < hV.mk V w
      rw [← he,hw.1 x hx.le,unkilledPassageFiniteIffPositiveTimeExceedanceV1]
      constructor
      · rintro ⟨t,ht,h⟩
        exact ⟨t,h⟩
      · rintro ⟨t,ht⟩
        refine ⟨t,lt_of_le_of_ne zero_le ?_,ht⟩
        intro h
        rw [← h,hz] at ht
        linarith
    have htFin (w : Ω) (hw : ∀ t, Y t w = -X t w) :
        tauMinus (shifted Y x) 0 w ≠ ⊤ ↔ w ∈ E := by
      have hs : {t : WithTop NNReal | ∃ u : NNReal, 0 < u ∧ (u : WithTop NNReal) = t ∧
            shifted Y x u w < 0} =
          (fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w} := by
        ext t
        constructor
        · rintro ⟨u,hu,hut,hx'⟩
          refine ⟨u,⟨hu,WithTop.coe_lt_top _,?_⟩,hut⟩
          change x+Y u w < 0 at hx'
          rw [hw] at hx'
          linarith
        · rintro ⟨u,⟨hu,_,hx'⟩,hut⟩
          refine ⟨u,hu,hut,?_⟩
          change x+Y u w < 0
          rw [hw]
          linarith
      change sInf _ ≠ ⊤ ↔ sInf _ ≠ ⊤
      rw [hs]
    have hEq : (fun w => discountedAt 0 (tauMinus (shifted Y x) 0 w)) =ᵐ[P]
        S.indicator (fun _ : Ω => (1:ℝ)) := by
      filter_upwards [hY,hES] with w hw he
      have hs : w ∈ E ↔ w ∈ S := Iff.of_eq he
      by_cases hfin : tauMinus (shifted Y x) 0 w = ⊤
      · have hn : w ∉ S := fun h => (htFin w hw).2 (hs.mpr h) hfin
        simp [hfin,discountedAt,Set.indicator_of_notMem hn]
      · have hp := hs.mp ((htFin w hw).mp hfin)
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        simp [← hu,discountedAt,Set.indicator_of_mem hp]
    change (∫ w, discountedAt 0 (tauMinus (shifted Y x) 0 w) ∂P) = (P E).toReal
    rw [integral_congr_ae hEq,integral_indicator hS, setIntegral_const,smul_eq_mul,mul_one,measure_congr hES]
    rfl

  have positiveHalflineOccupationSetLawToTailTestV1
      {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
      (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [SigmaFinite μ]
      (Z : Ω × T → ℝ) (hZ : Measurable Z) (B : Set (Ω × T)) (hB : MeasurableSet B)
      (x b : ℝ) (hb : 0 < b) (c : ENNReal)
      (hlaw : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi x →
          (∫⁻ t, P {w | (w,t) ∈ B ∧ Z (w,t) ∈ A} ∂μ) = c * volume A)
      (f : ℝ → ENNReal) (hf : Measurable f) :
      (∫⁻ w, ∫⁻ t, (if (w,t) ∈ B ∧ x+b < Z (w,t) then f (Z (w,t)) else 0) ∂μ ∂P) =
        c * ∫⁻ y in Ioi (x+b), f y ∂volume := by
    classical
    let D := B ∩ Z ⁻¹' Ioi (x+b)
    have hD : MeasurableSet D := hB.inter (hZ measurableSet_Ioi)
    let Q := (P.prod μ).restrict D
    have hPush : Q.map Z = c • ((volume : Measure ℝ).restrict (Ioi (x+b))) := by
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply hZ hA,show Q = _ from rfl,Measure.restrict_apply (hZ hA)]
      let A' := A ∩ Ioi (x+b)
      have ha' : MeasurableSet A' := hA.inter measurableSet_Ioi
      have hass : A' ⊆ Ioi x := fun z hz => (lt_add_of_pos_right x hb).trans hz.2
      have he : Z ⁻¹' A ∩ D = B ∩ Z ⁻¹' A' := by ext z; simp only [A',D,mem_inter_iff,mem_preimage]; tauto
      rw [he]
      have hj := hB.inter (hZ ha')
      have hswap : (P.prod μ) (B ∩ Z ⁻¹' A') =
          ∫⁻ t, P {w | (w,t) ∈ B ∧ Z (w,t) ∈ A'} ∂μ := by
        rw [Measure.prod_apply_symm hj]
        rfl
      rw [hswap,hlaw A' ha' hass,Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul]
    have hfm : Measurable (D.indicator (f ∘ Z)) := (hf.comp hZ).indicator hD
    calc
      _ = ∫⁻ z, D.indicator (f ∘ Z) z ∂P.prod μ := by
        rw [lintegral_prod _ hfm.aemeasurable]
        apply lintegral_congr
        intro w
        apply lintegral_congr
        intro t
        simp only [D, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Function.comp_apply]
      _ = ∫⁻ z, f (Z z) ∂Q := lintegral_indicator hD _
      _ = ∫⁻ y, f y ∂Q.map Z := (lintegral_map hf hZ).symm
      _ = _ := by rw [hPush,lintegral_smul_measure,smul_eq_mul]

  have shiftedLevyTailTestIntegralV1
      (Pi : Measure ℝ) (x a b : ℝ) :
      (∫⁻ y in Ioi (x+b), Pi (Ioi (y+a)) ∂volume) =
        ∫⁻ z in Ioi (x+a+b), Pi (Ioi z) ∂volume := by
    classical
    let f (z : ℝ) := Pi (Ioi z)
    have hf : Measurable f :=
      (show Antitone f from (fun r s hrs => measure_mono (Ioi_subset_Ioi hrs))).measurable
    let F := (Ioi (x+a+b)).indicator f
    have hF : Measurable F := hf.indicator measurableSet_Ioi
    have he : (fun y : ℝ => F (y+a)) = (Ioi (x+b)).indicator (fun y => f (y+a)) := by
      funext y
      have he' : y+a ∈ Ioi (x+a+b) ↔ y ∈ Ioi (x+b) := by
        change x+a+b < y+a ↔ x+b < y
        constructor <;> intro h <;> linarith
      simp only [F,Set.indicator_apply,he']
    have hm : Measure.map (fun y : ℝ => y+a) volume = (volume : Measure ℝ) :=
      (measurePreserving_add_right (volume : Measure ℝ) a).map_eq
    have h := lintegral_map (μ := (volume : Measure ℝ)) (g := fun y : ℝ => y+a) hF (measurable_id.add measurable_const)
    rw [hm] at h
    rw [← lintegral_indicator measurableSet_Ioi,← he,← h]
    exact lintegral_indicator measurableSet_Ioi f

  have sourceRuinWeightedOccupationOfInitialCapitalV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
      (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b s Pi)
      (hSpec : Pi (Iio 0) = 0) (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0)
      (x a z : ℝ) (hx : 0 < x) (hz : 0 < z) :
      (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        if ((Real.toNNReal u : NNReal) : WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
            x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) =
        ENNReal.ofReal ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
          |∫ w, X 1 w ∂P|) * ∫⁻ v : ℝ in Ioi (x+a+z), Pi (Ioi v) ∂volume := by
    classical
    let m := -(∫ w, X 1 w ∂P)
    have hm : 0 < m := neg_pos.mpr hNeg
    have hm' : |∫ w, X 1 w ∂P| = m := abs_of_neg hNeg
    obtain ⟨D,hDm,hDE,hI,hM⟩ :=
      reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1 P X b s Pi hX hT hSpec hInt hNeg
    have hRu := downExpectationAtZeroEqualsReflectedRuinProbabilityV1 P X D.X hX hDE x hx
    let c := ENNReal.ofReal ((1-downExpectation P D.X 0 x)/m)
    obtain ⟨G,hG,hmG,hGood⟩ := hX.2.2.2.2.exists_measurable_mem
    let Y (t : NNReal) (w : Ω) := if w ∈ G then X t w else 0
    have hYm (t : NNReal) : Measurable (Y t) := Measurable.ite hmG (hX.1 t) measurable_const
    have hr (w : Ω) (t : NNReal) : ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
      by_cases hw : w ∈ G
      · simpa only [Y,if_pos hw] using (hGood w hw t).1
      · simpa only [Y,if_neg hw] using (continuous_const.continuousWithinAt :
          ContinuousWithinAt (fun _ : NNReal => (0 : ℝ)) (Ici t) t)
    have hAE : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
      filter_upwards [show ∀ᵐ w ∂P, w ∈ G from ae_iff.mpr hG] with w hw t
      simp [Y,hw]
    have hjoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hYm hr
    let τ := firstEntranceTime X 0 (Ioi x)
    have hτ := Kyprianou.Ch06.strictUpperEntranceAEMeasurable P X hX x
    let τ' := hτ.mk τ
    have htau (w : Ω) (hw : ∀ t, D.X t w = -X t w) : τ w = tauMinus (shifted D.X x) 0 w := by
      apply congrArg sInf
      ext k
      constructor
      · rintro ⟨u,⟨hu,hex⟩,rfl⟩
        refine ⟨u,hu,rfl,?_⟩
        change x+D.X u w < 0
        rw [hw]
        have hz' : x < X u w := by simpa only [zero_add,Set.mem_Ioi] using hex
        linarith
      · rintro ⟨u,hu,rfl,hlt⟩
        refine ⟨u,⟨hu,?_⟩,rfl⟩
        change x+D.X u w < 0 at hlt
        rw [hw] at hlt
        change x < 0 + X u w
        linarith
    let Z (p : Ω × NNReal) := x-Y p.2 p.1
    let B : Set (Ω × NNReal) := {p | (p.2 : WithTop NNReal) < τ' p.1}
    have hZ : Measurable Z := measurable_const.sub (hjoint.comp (measurable_snd.prodMk measurable_fst))
    have hB : MeasurableSet B := measurableSet_lt (by fun_prop) (hτ.measurable_mk.comp measurable_fst)
    let Z' (p : Ω × ℝ) := Z (p.1,p.2.toNNReal)
    let B' := (fun p : Ω × ℝ => (p.1,p.2.toNNReal)) ⁻¹' B
    have hpair : Measurable (fun p : Ω × ℝ => (p.1,p.2.toNNReal)) :=
      measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)
    have hOcc (A : Set ℝ) (hA : MeasurableSet A) (hAx : A ⊆ Ioi x) :
        (∫⁻ u : ℝ in Ioi 0, P {w | (w,u) ∈ B' ∧ Z' (w,u) ∈ A} ∂volume) = c*volume A := by
      let f (t : NNReal) := P {w | (w,t) ∈ B ∧ Z (w,t) ∈ A}
      have hf : Measurable f := measurable_measure_prodMk_right (hB.inter (hZ hA))
      have he (t : NNReal) : f t = P {w | (t : WithTop NNReal) < tauMinus (shifted D.X x) 0 w ∧
          shifted D.X x t w ∈ A} := by
        apply measure_congr
        filter_upwards [hDE,hAE,hτ.ae_eq_mk] with w hw hy hv
        change (((t:WithTop NNReal)<τ' w) ∧ x-Y t w ∈ A) =
          (((t:WithTop NNReal) < tauMinus (shifted D.X x) 0 w) ∧ x+D.X t w ∈ A)
        change τ w = τ' w at hv
        rw [← hv,htau w hw,hy,hw,sub_eq_add_neg]
      change (∫⁻ u : ℝ in Ioi 0, f u.toNNReal ∂volume) = _
      rw [restrict_Ioi_eq_restrict_Ici,← lintegral_map hf measurable_real_toNNReal]
      change (∫⁻ t, f t ∂positiveTimeLebesgue) = _
      simp_rw [he]
      exact positiveMeanHalflineKilledOccupationAboveStartV1 P D m hI hM hm x hx.le A hA hAx
    let f (y : ℝ) := Pi (Ioi (y+a))
    have hf : Measurable f :=
      ((show Antitone (fun y : ℝ => Pi (Ioi y)) from fun r s h => measure_mono (Ioi_subset_Ioi h)).measurable).comp (measurable_id.add measurable_const)
    have h := positiveHalflineOccupationSetLawToTailTestV1 P (volume.restrict (Ioi (0:ℝ)))
      Z' (hZ.comp hpair) B' (hpair hB) x z hz c hOcc f hf
    have he : (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        if ((Real.toNNReal u : NNReal):WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
          x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) =
      (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        if (w,u) ∈ B' ∧ x+z < Z' (w,u) then f (Z' (w,u)) else 0 ∂volume ∂P) := by
      apply lintegral_congr_ae
      filter_upwards [hAE,hτ.ae_eq_mk] with w hw ht
      apply lintegral_congr
      intro u
      change τ w = τ' w at ht
      simp only [B',B,mem_preimage,mem_setOf_eq,Z',Z,f,hw,← ht,τ]
    rw [he,h,hm',← hRu]
    congr 1
    exact shiftedLevyTailTestIntegralV1 Pi x a z

  have ruinThresholdRectangleEqualsKilledOccupationIntegrandV1
      (f : NNReal → ℝ) (x a b : ℝ) (Pi : Measure ℝ)
      (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (h0 : f 0 = 0)
      (t : NNReal) (ht : 0 < t) (hB : BddAbove {z : ℝ | ∃ r : NNReal, r < t ∧ z = f r})
      (tau : WithTop NNReal)
      (hTau : tau = sInf {z : WithTop NNReal | ∃ r : NNReal, 0 < r ∧ (r : WithTop NNReal) = z ∧ x < f r})
      (hn : (t : WithTop NNReal) ≠ tau) :
      let M := sSup {z : ℝ | ∃ r : NNReal, r < t ∧ z = f r}
      (if 0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧
            x-M+(M-f t) ∈ Ioi (x+b) then
          Pi {z : ℝ | 0 < z-(x-M+(M-f t)) ∧ z-(x-M+(M-f t)) ∈ Ioi a} else 0) =
      (if (t : WithTop NNReal) < tau ∧ x+b < x-f t then
          Pi (Ioi (x-f t+a)) else 0) := by
    dsimp only
    let S := {z : ℝ | ∃ r : NNReal, r<t ∧ z=f r}
    let M := sSup S
    have h0m : 0 ∈ S := ⟨0,ht,h0.symm⟩
    have hMp : 0 ≤ M := le_csSup hB h0m
    have hh : M ≤ x ↔ (t : WithTop NNReal) < tau := by
      constructor
      · intro h
        apply lt_of_le_of_ne _ hn
        rw [hTau]
        apply le_sInf
        rintro z ⟨r,hr,rfl,hxr⟩
        change (t : WithTop NNReal) ≤ (r : WithTop NNReal)
        apply WithTop.coe_le_coe.mpr
        by_contra! hrt
        exact (not_lt_of_ge ((le_csSup hB (show f r ∈ S from ⟨r,hrt,rfl⟩)).trans h)) hxr
      · intro h
        apply csSup_le ⟨0,h0m⟩
        rintro z ⟨r,hr,rfl⟩
        by_contra! hz
        have hrp : 0 < r := by
          by_contra! he
          have h': r = 0 := le_antisymm he zero_le
          rw [h',h0] at hz
          linarith
        have hlt : tau ≤ (r : WithTop NNReal) := by
          rw [hTau]
          exact sInf_le ⟨r,hrp,rfl,hz⟩
        exact (not_lt_of_ge (h.trans_le hlt).le) (WithTop.coe_lt_coe.mpr hr)
    have hEq : x-M+(M-f t)=x-f t := by ring
    change (if 0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧ x-M+(M-f t) ∈ Ioi (x+b) then _ else _) = _
    rw [hEq]
    have hc : (0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧ x-f t ∈ Ioi (x+b))
        ↔ ((t : WithTop NNReal) < tau ∧ x+b < x-f t) := by
      constructor
      · rintro ⟨_,hm,_,_,hz⟩
        exact ⟨hh.mp hm,hz⟩
      · rintro ⟨h,hz⟩
        have hm := hh.mpr h
        exact ⟨hMp,hm,by linarith,⟨by linarith,by linarith⟩,hz⟩
    simp only [hc]
    split_ifs
    · congr 1
      ext z
      change 0 < z-(x-f t) ∧ a < z-(x-f t) ↔ x-f t+a < z
      constructor
      · intro h; linarith [h.2]
      · intro h; constructor <;> linarith
    · rfl

  have heavyRuinJointQuintupleRectangleEventV1
      {W : Type} [MeasurableSpace W] (P : Measure W)
      (X Xleft : NNReal → W → Real) (x alpha u v : Real)
      (hx : 0 < x) (ha : 0 < alpha) (hu : 0 < u)
      (hZero : ∀ᵐ w ∂P, X 0 w = 0) :
      let lifetime : W → WithTop NNReal := fun _ => ⊤
      P {w | Kyprianou.Ch05.PassageFinite X lifetime x w ∧
            u < Kyprianou.Ch05.passageOvershoot X lifetime x w / (x/alpha) ∧
            v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x w) w) / (x/alpha)} =
      P {w | let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x w
            let g := lastMaximumContactBeforeUpcrossing X x w
            let high := maximumBeforeUpcrossing X x w
            Kyprianou.Ch05.PassageFinite X lifetime x w ∧
            tau-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
            X tau w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft tau w ∈ Ioi (x+v*(x/alpha)) ∧
            x-high ∈ Icc (0:Real) x} := by
    dsimp only
    let death : W → WithTop NNReal := fun _ => ⊤
    have hd : 0 < x/alpha := div_pos hx ha
    have hU : 0 < u*(x/alpha) := mul_pos hu hd
    apply measure_congr
    filter_upwards [hZero] with w hw
    let t := Kyprianou.Ch05.passageFiniteTime X death x w
    let g := lastMaximumContactBeforeUpcrossing X x w
    let h := sSup {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
    change (Kyprianou.Ch05.PassageFinite X death x w ∧
        u < (X t w-x)/(x/alpha) ∧ v < (-Xleft t w)/(x/alpha)) =
      (Kyprianou.Ch05.PassageFinite X death x w ∧
        t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
        X t w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft t w ∈ Ioi (x+v*(x/alpha)) ∧
        x-h ∈ Icc (0:Real) x)
    apply propext
    constructor
    · rintro ⟨hf,hou,hov⟩
      have hu' : u*(x/alpha) < X t w-x := (lt_div_iff₀ hd).mp hou
      have hv' : v*(x/alpha) < -Xleft t w := (lt_div_iff₀ hd).mp hov
      have hXt : x < X t w := sub_pos.mp (hU.trans hu')
      have hX0 : X 0 w ≤ x := hw.symm ▸ hx.le
      obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
        ⟨hf,rfl,hXt⟩
      have hBound : BddAbove {z : Real | ∃ r : NNReal, r < t ∧ z = X r w} :=
        ⟨x,by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr⟩
      have hz : 0 ≤ h := by
        have he := le_csSup hBound (show X 0 w ∈ {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
          from ⟨0,ht,rfl⟩)
        simpa [hw] using he
      have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
      exact ⟨hf,trivial,trivial,hu',by change x+v*(x/alpha)<x-Xleft t w; linarith,
        ⟨sub_nonneg.mpr hhx,by linarith⟩⟩
    · rintro ⟨hf,_,_,hou,hov,_⟩
      refine ⟨hf,(lt_div_iff₀ hd).mpr hou,(lt_div_iff₀ hd).mpr ?_⟩
      change x+v*(x/alpha)<x-Xleft t w at hov
      linarith

  have sourceJointRuinProbabilityAsKilledLevyTailOccupationV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Xleft : NNReal → Ω → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
      (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b s Pi)
      (hL : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
      (x a z : ℝ) (hx : 0 < x) (ha : 0 < a) (hz : 0 < z) :
      P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
            a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
            z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w} =
      (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        if ((Real.toNNReal u : NNReal) : WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
            x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) := by
    classical
    have hEv := heavyRuinJointQuintupleRectangleEventV1 P X Xleft x x a z hx hx ha hX.2.1
    dsimp only at hEv
    simp only [div_self hx.ne',div_one,mul_one] at hEv
    rw [hEv,quintupleJumpLawAsPrePassageOccupationV1 P X Xleft b s Pi hX hT hL x hx
      univ univ (Ioi a) (Ioi (x+z)) (Icc 0 x) MeasurableSet.univ MeasurableSet.univ
      measurableSet_Ioi measurableSet_Ioi measurableSet_Icc (fun _ h => ha.trans h)
      (fun _ h => (add_pos hx hz).le.trans h.le) (fun _ h => h)]
    apply lintegral_congr_ae
    filter_upwards [hX.2.1,hX.2.2.2.2,hL] with w h0 hpath hleft
    let f : NNReal → ℝ := fun t => X t w
    let tau := firstEntranceTime X 0 (Ioi x) w
    have hr (t : NNReal) : Tendsto f (𝓝[≥] t) (𝓝 (f t)) := (hpath t).1
    have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l) := by
      rcases (hpath t).2 with rfl | h
      · exact ⟨0,by simp⟩
      · exact h
    let S := {t : NNReal | ¬ ContinuousAt f t}
    have hS : S.Countable := Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1 f hr (fun t _ => hl t)
    let bad : Set ℝ := ((fun t : NNReal => (t:ℝ)) '' S) ∪ {((tau.untopD 0 : NNReal):ℝ)}
    have hbad : bad.Countable := (hS.image _).union (countable_singleton _)
    have good : ∀ᵐ u : ℝ ∂volume, u ∉ bad := by
      apply ae_iff.mpr
      simpa only [not_not,Set.setOf_mem_eq] using hbad.measure_zero (volume : Measure ℝ)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae good] with u hup hg
    have hup' : 0 < u := hup
    let t := u.toNNReal
    have hcoe : (t:ℝ)=u := Real.coe_toNNReal _ hup'.le
    have ht : 0 < t := Real.toNNReal_pos.mpr hup'
    have hct : ContinuousAt f t := by
      by_contra hc
      exact hg (Or.inl ⟨t,hc,hcoe⟩)
    have hne : (t : WithTop NNReal) ≠ tau := by
      intro he
      apply hg
      right
      simp only [mem_singleton_iff,← he]
      change u = (t : ℝ)
      exact hcoe.symm
    letI : NeBot (𝓝[<] t) := nhdsWithin_Iio_neBot' ⟨0,ht⟩ le_rfl
    have hLt : Xleft t w = f t := tendsto_nhds_unique (hleft t ht) hct.continuousWithinAt
    have hBound : BddAbove {y : ℝ | ∃ r : NNReal, r<t ∧ y=f r} := by
      obtain ⟨C,hC⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨C,?_⟩
      rintro _ ⟨r,hrt,rfl⟩
      exact hC ⟨⟨r,⟨zero_le,hrt.le⟩⟩,rfl⟩
    have hTau : tau = sInf {k : WithTop NNReal | ∃ r : NNReal, 0 < r ∧ ↑r=k ∧ x < f r} := by
      apply congrArg sInf
      ext k
      constructor
      · rintro ⟨r,⟨hr,hi⟩,rfl⟩
        exact ⟨r,hr,rfl,by simpa only [zero_add,mem_Ioi] using hi⟩
      · rintro ⟨r,hr,rfl,hi⟩
        exact ⟨r,⟨hr,by simpa only [zero_add,mem_Ioi] using hi⟩,rfl⟩
    have hm := ruinThresholdRectangleEqualsKilledOccupationIntegrandV1 f x a z Pi hx ha hz h0 t ht hBound tau hTau hne
    dsimp only
    simp only [mem_univ,true_and]
    change Xleft u.toNNReal w = X u.toNNReal w at hLt
    rw [hLt]
    exact hm

  intro x a z hx ha hz
  rw [sourceJointRuinProbabilityAsKilledLevyTailOccupationV1 P X Xleft b sigma2 Pi hX hTriplet hLeft x a z hx ha hz]
  rw [sourceRuinWeightedOccupationOfInitialCapitalV1 P X b sigma2 Pi hX hTriplet hSpectralPositive hMeanFinite hMeanNegative x a z hx hz,ENNReal.toReal_mul]
  have hP : (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal ≤ 1 := by
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top (show P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w} ≤ 1 from prob_le_one)
    simpa only [ENNReal.toReal_one] using hh
  rw [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hP) (abs_nonneg _))]
  have hM : Measurable (fun y : ℝ => Pi (Ioi y)) :=
    (show Antitone (fun y : ℝ => Pi (Ioi y)) from fun r t hrt => measure_mono (Ioi_subset_Ioi hrt)).measurable
  have hF : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi (x+a+z)), Pi (Ioi y) < ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := (show 0 < x+a+z by linarith).trans hy
    apply lt_top_iff_ne_top.mpr
    intro htop
    have hp := hRegularTail.1 y hy'
    change 0 < (Pi (Ioi y)).toReal at hp
    simp [htop] at hp
  rw [integral_toReal hM.aemeasurable hF]
