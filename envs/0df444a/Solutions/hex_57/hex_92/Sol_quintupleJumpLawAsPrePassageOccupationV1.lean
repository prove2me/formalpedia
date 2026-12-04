-- Prove2me | solution 1 for quintupleJumpLawAsPrePassageOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:18:36.84055+00:00
-- url     : https://prove2.me/submissions/798d5ac7-e6b8-449f-9244-ef12d7b3460f

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_3b.hex_82.Thm_strictPrefixContactGraphStronglyPredictableV1
import Theorems.hex_1d.hex_75.Thm_strictPrefixRunningHighStronglyPredictableV1
import Theorems.hex_ac.hex_5b.Thm_quintupleContactGraphMeasurableOnPastV1
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_fc.hex_46.Thm_predictableCompensationFromMeasurableRandomMeasureRectanglesV1
import Theorems.hex_77.hex_9b.Thm_intrinsicJumpGraphCountAEMeasurableAllPathsV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_52.hex_f2.Thm_intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
import Theorems.hex_fc.hex_d4.Thm_arbitraryLIntegralPreservedByCompletionV1
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_12.hex_b5.Thm_originalLevyGlobalIntrinsicJumpCountMeanV1
import Theorems.hex_09.hex_18.Thm_completedNaturalOriginalFutureJumpCountMeanV1
import Theorems.hex_f0.hex_f7.Thm_quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem quintupleRectangleAndOccupationPreservedByPathVersionsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Pi : Measure ℝ)
    (X Xleft Y Yleft : NNReal → Omega → ℝ)
    (hEq : ∀ᵐ w ∂P, (∀ t : NNReal, Y t w = X t w) ∧
      ∀ t : NNReal, 0 < t → Yleft t w = Xleft t w)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (x : ℝ) (hx : 0 < x) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAu : ∀ u : ℝ, u ∈ Au → 0 < u) :
    let event (A Aleft : NNReal → Omega → ℝ) : Set Omega :=
      {w | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
        let tau := Kyprianou.Ch05.passageFiniteTime A lifetime x w
        let g := lastMaximumContactBeforeUpcrossing A x w
        let high := maximumBeforeUpcrossing A x w
        Kyprianou.Ch05.PassageFinite A lifetime x w ∧
          (tau-g) ∈ At ∧ g ∈ As ∧ (A tau w-x) ∈ Au ∧
          (x-Aleft tau w) ∈ Av ∧ (x-high) ∈ Ay}
    let occ (A Aleft : NNReal → Omega → ℝ) : ENNReal :=
      ∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        let t := u.toNNReal
        let g := sSup {r : NNReal | r < t ∧ A r w = Kyprianou.Ch06.runningMaximum A r w}
        let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = A r w}
        let d := high - Aleft t w
        if (t-g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x-high) ∈ Ay ∧ (x-high+d) ∈ Av
        then Pi {z : ℝ | 0 < z-(x-high+d) ∧ z-(x-high+d) ∈ Au} else 0 ∂volume ∂P
    P (event X Xleft) = P (event Y Yleft) ∧ occ X Xleft = occ Y Yleft := by
  classical
  dsimp only
  constructor
  · apply measure_congr
    filter_upwards [hEq,h0] with w hw hX0
    obtain ⟨hY,hLeft⟩ := hw
    have hM (r : NNReal) : Kyprianou.Ch06.runningMaximum Y r w =
        Kyprianou.Ch06.runningMaximum X r w := by
      unfold Kyprianou.Ch06.runningMaximum
      simp only [hY]
    let death : Omega → WithTop NNReal := fun _ => ⊤
    let t := Kyprianou.Ch05.passageFiniteTime X death x w
    have hT : Kyprianou.Ch05.strictUpcrossing Y death x w =
        Kyprianou.Ch05.strictUpcrossing X death x w := by
      unfold Kyprianou.Ch05.strictUpcrossing
      simp only [hY]
    have hT' : Kyprianou.Ch05.passageFiniteTime Y death x w = t := by
      unfold Kyprianou.Ch05.passageFiniteTime t
      rw [hT]
      rfl
    have hF : Kyprianou.Ch05.PassageFinite Y death x w ↔
        Kyprianou.Ch05.PassageFinite X death x w := by
      unfold Kyprianou.Ch05.PassageFinite
      rw [hT]
    have hg : lastMaximumContactBeforeUpcrossing Y x w = lastMaximumContactBeforeUpcrossing X x w := by
      unfold lastMaximumContactBeforeUpcrossing
      change sSup {r : NNReal | r < Kyprianou.Ch05.passageFiniteTime Y death x w ∧
        Y r w = Kyprianou.Ch06.runningMaximum Y r w} =
        sSup {r : NNReal | r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}
      simp only [hT',hY,hM]
    have hh : maximumBeforeUpcrossing Y x w = maximumBeforeUpcrossing X x w := by
      unfold maximumBeforeUpcrossing
      change sSup {h : ℝ | ∃ r : NNReal, r < Kyprianou.Ch05.passageFiniteTime Y death x w ∧ h = Y r w} =
        sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
      simp only [hT',hY]
    let g := lastMaximumContactBeforeUpcrossing X x w
    let H := maximumBeforeUpcrossing X x w
    apply propext
    change (Kyprianou.Ch05.PassageFinite X death x w ∧ (t-g) ∈ At ∧ g ∈ As ∧
        (X t w-x) ∈ Au ∧ (x-Xleft t w) ∈ Av ∧ (x-H) ∈ Ay) ↔
      (Kyprianou.Ch05.PassageFinite Y death x w ∧
        (Kyprianou.Ch05.passageFiniteTime Y death x w-lastMaximumContactBeforeUpcrossing Y x w) ∈ At ∧
        lastMaximumContactBeforeUpcrossing Y x w ∈ As ∧
        (Y (Kyprianou.Ch05.passageFiniteTime Y death x w) w-x) ∈ Au ∧
        (x-Yleft (Kyprianou.Ch05.passageFiniteTime Y death x w) w) ∈ Av ∧
        (x-maximumBeforeUpcrossing Y x w) ∈ Ay)
    rw [hT',hg,hh,hF,hY t]
    by_cases hz : t = 0
    · have hn : (X t w-x) ∉ Au := by
        intro h
        have hp := hAu _ h
        rw [hz,hX0,zero_sub] at hp
        linarith
      simp [hn,g,H]
    · rw [hLeft t (bot_lt_iff_ne_bot.mpr hz)]
  · apply lintegral_congr_ae
    filter_upwards [hEq] with w hw
    obtain ⟨hY,hLeft⟩ := hw
    have hM (r : NNReal) : Kyprianou.Ch06.runningMaximum Y r w =
        Kyprianou.Ch06.runningMaximum X r w := by
      unfold Kyprianou.Ch06.runningMaximum
      simp only [hY]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    have ht : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
    simp only [hY,hM,hLeft u.toNNReal ht]

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem allGoodOriginalLevyVersionWithCanonicalLeftV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Ω → ℝ)
    (b : ℝ) (σ : NNReal) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b σ ν)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft) :
    ∃ Y : NNReal → Ω → ℝ,
      IsRealLevyProcess P Y ∧ IsLevyKhintchineTriplet P Y b σ ν ∧
      (∀ w, Y 0 w = 0) ∧ (∀ w t, ContinuousWithinAt (fun u => Y u w) (Ici t) t) ∧
      (∀ w t, 0 < t → Tendsto (fun u => Y u w) (𝓝[<] t) (𝓝 (Function.leftLim (fun u => Y u w) t))) ∧
      (∀ᵐ w ∂P, (∀ t, Y t w = X t w) ∧
        ∀ t, 0 < t → Function.leftLim (fun u => Y u w) t = Xleft t w) := by
  classical
  obtain ⟨G,hG,hmG,hGood⟩ := (hX.2.1.and (hX.2.2.2.2.and hLeft)).exists_measurable_mem
  let Y (t : NNReal) (w : Ω) := if w ∈ G then X t w else 0
  have hmy (t : NNReal) : Measurable (Y t) := Measurable.ite hmG (hX.1 t) measurable_const
  have he (w : Ω) (hw : w ∈ G) (t : NNReal) : Y t w = X t w := by simp [Y,hw]
  have h0 (w : Ω) : Y 0 w = 0 := by
    by_cases hw : w ∈ G
    · rw [he w hw, (hGood w hw).1]
    · simp [Y,hw]
  have hRight (w : Ω) (t : NNReal) : ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    by_cases hw : w ∈ G
    · simpa only [he w hw] using ((hGood w hw).2.1 t).1
    · simpa only [Y,if_neg hw] using (continuous_const.continuousWithinAt :
        ContinuousWithinAt (fun _ : NNReal => (0 : ℝ)) (Ici t) t)
  have hGae : ∀ᵐ w ∂P, w ∈ G := ae_iff.mpr hG
  have hev : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := hGae.mono he
  have hLeftRaw (w : Ω) (t : NNReal) (ht : 0 < t) :
      ∃ l, Tendsto (fun u => Y u w) (𝓝[<] t) (𝓝 l) := by
    by_cases hw : w ∈ G
    · exact ⟨Xleft t w, by simpa only [he w hw] using (hGood w hw).2.2 t ht⟩
    · exact ⟨0, by simpa only [Y,if_neg hw] using (tendsto_const_nhds :
        Tendsto (fun _ : NNReal => (0 : ℝ)) (𝓝[<] t) (𝓝 0))⟩
  have hLeftCanon (w : Ω) (t : NNReal) (ht : 0 < t) :
      Tendsto (fun u => Y u w) (𝓝[<] t) (𝓝 (Function.leftLim (fun u => Y u w) t)) := by
    have h := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun u => Y u w) (a := t) (by simpa using hLeftRaw w t ht)
    unfold Function.leftLimWithin at h
    rwa [show Iio t ∩ (univ : Set NNReal) = Iio t from inter_univ _] at h
  have hY : IsRealLevyProcess P Y := by
    refine ⟨hmy, Filter.Eventually.of_forall h0, ?_, ?_, ?_⟩
    · intro s t
      exact (Measure.map_congr (hev.mono (fun w hw => by simp only [hw]))).trans
        ((hX.2.2.1 s t).trans (Measure.map_congr (hev.mono (fun w hw => (hw t).symm))))
    · intro n times hTime A hA
      have hEvt : P {w | ∀ i, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
          P {w | ∀ i, X (times i.succ) w - X (times i.castSucc) w ∈ A i} := by
        apply measure_congr
        filter_upwards [hev] with w hw
        change (∀ i, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i) =
          (∀ i, X (times i.succ) w - X (times i.castSucc) w ∈ A i)
        simp only [hw]
      rw [hEvt, hX.2.2.2.1 n times hTime A hA]
      apply Finset.prod_congr rfl
      intro i hi
      apply measure_congr
      filter_upwards [hev] with w hw
      change (X (times i.succ) w - X (times i.castSucc) w ∈ A i) =
        (Y (times i.succ) w - Y (times i.castSucc) w ∈ A i)
      simp only [hw]
    · exact Filter.Eventually.of_forall (fun w t => ⟨hRight w t,
        if ht : t = 0 then Or.inl ht else Or.inr (hLeftRaw w t (pos_of_ne_zero ht))⟩)
  have hTY : IsLevyKhintchineTriplet P Y b σ ν := by
    refine ⟨hT.1,hT.2.1,hT.2.2.1,?_⟩
    intro t q
    rw [show (∫ w, Complex.exp (Complex.I * ((q * Y t w : ℝ) : ℂ)) ∂P) =
          ∫ w, Complex.exp (Complex.I * ((q * X t w : ℝ) : ℂ)) ∂P by
      apply integral_congr_ae
      filter_upwards [hev] with w hw
      rw [hw]]
    exact hT.2.2.2 t q
  refine ⟨Y,hY,hTY,h0,hRight,hLeftCanon,?_⟩
  filter_upwards [hGae] with w hw
  refine ⟨he w hw,?_⟩
  intro t ht
  have hpos : Tendsto Real.toNNReal (𝓝[<] (t:ℝ)) (𝓝[<] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      by_cases hr0 : 0 ≤ r
      · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hr
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr0)]
        exact ht
  letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  letI : (𝓝[<] t).NeBot := hpos.neBot
  exact tendsto_nhds_unique (hLeftCanon w t ht)
    (by simpa only [he w hw] using (hGood w hw).2.2 t ht)

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem completeNaturalQuintuplePredictableCoordinatesOfGoodLevyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (Y : NNReal → Ω → ℝ) (hY : IsRealLevyProcess P Y)
    (h0 : ∀ w, Y 0 w = 0)
    (hR : ∀ w t, ContinuousWithinAt (fun r => Y r w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun r => Y r w) (𝓝[<] t) (𝓝 (Function.leftLim (fun r => Y r w) t))) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F ∧
      (∀ w, Measurable (fun t => Y t w)) ∧
      (∀ w, Measurable (fun t => Function.leftLim (fun r => Y r w) t)) ∧
      (∀ w t, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = Y r w}) ∧
      IsStronglyPredictable F (fun t w => sSup {r : NNReal | r < t ∧ Y r w = runningMaximum Y r w}) ∧
      IsStronglyPredictable F (fun t w => sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = Y r w}) ∧
      IsStronglyPredictable F (fun t w => Function.leftLim (fun r => Y r w) t) := by
  let L (t : NNReal) (w : Ω) := Function.leftLim (fun r => Y r w) t
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Y hY.1
  have hFnull (t : NNReal) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    rw [hF t]
    exact (show MeasurableSpace.generateFrom {B : Set Ω | ∃ N, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤
        PerfCorrMSQ.natFiltr Y t ⊔ MeasurableSpace.generateFrom {B : Set Ω |
          ∃ N, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} from le_sup_right) A
      (MeasurableSpace.measurableSet_generateFrom ⟨A,Measure.IsComplete.out' A hA,hA,subset_rfl⟩)
  have hFtrim (t : NNReal) : (P.trim (F.le t)).IsComplete := by
    constructor
    intro A hA
    obtain ⟨B,hAB,hB,hB0⟩ := @exists_measurable_superset_of_null Ω (F t) (P.trim (F.le t)) A hA
    have hB0' : P B = 0 := by rwa [trim_measurableSet_eq (F.le t) hB] at hB0
    exact hFnull t A (measure_mono_null hAB hB0')
  have hAdapt (t : NNReal) : @Measurable Ω ℝ (F t) inferInstance (Y t) := by
    have hle : MeasurableSpace.comap (Y t) inferInstance ≤ F t := by
      rw [hF t, PerfCorrMSQ.natFiltr]
      exact (le_iSup_of_le t (le_iSup (fun _ : t ≤ t => MeasurableSpace.comap (Y t) inferInstance) (le_rfl : t ≤ t))).trans le_sup_left
    intro S hS
    exact hle (Y t ⁻¹' S) ⟨S,hS,rfl⟩
  have hAdapt' : StronglyAdapted F Y := fun t => (hAdapt t).stronglyMeasurable
  have hProg : IsStronglyProgressive F Y :=
    StronglyAdapted.isStronglyProgressive_of_rightContinuous hAdapt' (fun w t => (hR w t).mono (fun _ h => (Set.mem_Ioi.mp h).le))
  have hL0 (w : Ω) : L 0 w = 0 := by simp [L,Function.leftLim,h0]
  have hLpre : IsStronglyPredictable F L := adaptedGenuineLeftLimitStronglyPredictableV1 F Y L hAdapt'
    (by rw [show L 0 = fun _ => 0 from funext hL0]; exact stronglyMeasurable_const) hL
  have hJointY := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hY.1 hR
  have hJointL : Measurable (fun p : NNReal × Ω => L p.1 p.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) from hLpre).measurable.mono
      F.predictable_le_prod le_rfl
  have hMY (w : Ω) : Measurable (fun t => Y t w) := hJointY.comp (measurable_id.prodMk measurable_const)
  have hML (w : Ω) : Measurable (fun t => L t w) := hJointL.comp (measurable_id.prodMk measurable_const)
  have hbR (w : Ω) (t : NNReal) : BddAbove ((fun r => Y r w) '' Icc 0 t) := by
    have hLin (r : NNReal) : ∃ l : ℝ, Tendsto (fun u => Y u w) (𝓝[Iio r] r) (𝓝 l) := by
      by_cases hr : r = 0
      · subst r; exact ⟨0, by simp⟩
      · exact ⟨_,hL w r (pos_of_ne_zero hr)⟩
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => Y t w) (fun t => (hR w t).tendsto) hLin t
    exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
  have hb (w : Ω) (t : NNReal) : BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = Y r w} :=
    (hbR w t).mono (by rintro h ⟨r,hr,rfl⟩; exact ⟨r,⟨zero_le,hr.le⟩,rfl⟩)
  have hb' (w : Ω) (t : NNReal) : BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ Y r w = h} :=
    (hbR w t).mono (by rintro h ⟨r,hr,rfl⟩; exact ⟨r,⟨zero_le,hr.le⟩,rfl⟩)
  have hFM : Kyprianou.Ch06.IsFiltration (fun t => (F t : MeasurableSpace Ω)) := ⟨fun _ _ h => F.mono h,F.le⟩
  have hMA := (Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous P (fun t => F t) Y hY hFM hFnull hAdapt).1
  have hMR (w : Ω) : ∀ t, ContinuousWithinAt (fun r => runningMaximum Y r w) (Ici t) t := by
    have hM : Monotone (fun t => runningMaximum Y t w) := by
      intro a b hab
      unfold runningMaximum
      apply csSup_le
      · exact ⟨Y 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact le_csSup (hbR w b) ⟨v,⟨hv.1,hv.2.trans hab⟩,rfl⟩
    have hdom (u : NNReal) : Y u w ≤ runningMaximum Y u w :=
      le_csSup (hbR w u) ⟨u,⟨zero_le,le_rfl⟩,rfl⟩
    have hrepr (t : NNReal) : runningMaximum Y t w = ⨆ u : Icc (0 : NNReal) t, Y u.1 w := by
      unfold runningMaximum
      rw [Set.image_eq_range]
      rfl
    exact AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
      (fun u => Y u w) (fun t => runningMaximum Y t w) hM hdom hrepr (hR w)
  have hMP : IsStronglyProgressive F (runningMaximum Y) :=
    StronglyAdapted.isStronglyProgressive_of_rightContinuous (fun t => (hMA t).stronglyMeasurable) (fun w t => (hMR w t).mono (fun _ h => (Set.mem_Ioi.mp h).le))
  let D : Set (NNReal × Ω) := {q | Y q.1 q.2 = runningMaximum Y q.1 q.2}
  have hD0 (w : Ω) : (0,w) ∈ D := by
    change Y 0 w = sSup ((fun r => Y r w) '' Icc (0 : NNReal) 0)
    simp
  have hG := strictPrefixContactGraphStronglyPredictableV1 P F hFtrim D
    (quintupleContactGraphMeasurableOnPastV1 F Y (runningMaximum Y) hProg hMP) hD0
  have hH := strictPrefixRunningHighStronglyPredictableV1 P F hFtrim Y hProg (fun t w => hb' w t)
  have hH' := hH
  simp_rw [@eq_comm _ (Y _ _)] at hH'
  exact ⟨F, hF, hMY, hML, hb, hG, hH', hLpre⟩

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem sigmaFiniteOfLevySquareIntegrabilityV1
    (ν : Measure ℝ) (hZero : ν {0} = 0)
    (hInt : (∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν) < ⊤) : SigmaFinite ν := by
  classical
  let E (n : ℕ) := {z : ℝ | 1 / ((n : ℝ) + 1) ≤ z ^ 2}
  let S (n : ℕ) := ({0} : Set ℝ) ∪ E n
  have hE (n : ℕ) : ν (E n) < ⊤ := by
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : MeasurableSet (E n) := measurableSet_le measurable_const (continuous_pow 2).measurable
    have hb : ENNReal.ofReal c * ν (E n) ≤
        ∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν := by
      calc
        _ = ∫⁻ z, (E n).indicator (fun _ => ENNReal.ofReal c) z ∂ν := by
          rw [lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ E n
          · rw [Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (le_min hc1 hz)
          · simp [Set.indicator_of_notMem hz]
    by_contra! hf
    rw [top_unique hf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))] at hb
    exact (not_le_of_gt hInt) hb
  apply Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S)
  · rintro B ⟨n,rfl⟩
    calc
      ν (S n) ≤ ν {0} + ν (E n) := measure_union_le _ _
      _ < ⊤ := by simpa [hZero] using hE n
  · ext z
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    by_cases h : z = 0
    · exact ⟨S 0, ⟨0,rfl⟩, Or.inl (Set.mem_singleton_iff.mpr h)⟩
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero h)
      exact ⟨S n, ⟨n,rfl⟩, Or.inr hn.le⟩

open MeasureTheory Set
set_option autoImplicit false

private theorem measurableOfAEMeasurableOnCompleteMeasureV1
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [μ.IsComplete] (f : A → B) (hf : AEMeasurable f μ) : Measurable f := by
  intro C hC
  let g := hf.mk f
  let N := {a | f a ≠ g a}
  have hN : μ N = 0 := ae_iff.mp hf.ae_eq_mk
  have hmN : MeasurableSet N := Measure.IsComplete.out' N hN
  have hmSmall (D : Set A) (hD : D ⊆ N) : MeasurableSet D :=
    Measure.IsComplete.out' D (measure_mono_null hD hN)
  have hSame : f ⁻¹' C = ((g ⁻¹' C) \ N) ∪ ((f ⁻¹' C) ∩ N) := by
    ext a
    by_cases ha : f a = g a <;> simp [N,ha]
  rw [hSame]
  exact ((hf.measurable_mk hC).diff hmN).union (hmSmall _ Set.inter_subset_right)

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem allPositiveIntrinsicPredictableIndicatorCompensationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X L : NNReal → Ω → ℝ) (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hX : ∀ t, Measurable (X t)) (hL0 : Measurable (L 0))
    (hR : ∀ w t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun r => X r w) (𝓝[<] t) (𝓝 (L t w)))
    (hmR : ∀ w, Measurable (fun t => X t w)) (hmL : ∀ w, Measurable (fun t => L t w))
    (hMean : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (∫⁻ w, pathJumpMeasure X L w S ∂P) = referenceIntensity ν S)
    (hRect : ∀ (u v : NNReal) (B : Set ℝ) (A : Set Ω),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ w, pathJumpMeasure X L w (Ioc (u : ℝ) (v : ℝ) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (u : ℝ) (v : ℝ) ×ˢ B) * P A)
    (E : Set ((NNReal × Ω) × ℝ)) (hE : MeasurableSet[F.predictable.prod inferInstance] E) :
    let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
    AEMeasurable (fun w => pathJumpMeasure X L w (S w)) P ∧
      (∫⁻ w, pathJumpMeasure X L w (S w) ∂P) =
        ∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z : ℝ | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P := by
  classical
  let M (w : Ω) := pathJumpMeasure X L w
  let Q := referenceIntensity ν
  letI : SFinite Q := by unfold Q referenceIntensity; infer_instance
  let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
  let J (n : ℕ) : Set (ℝ × ℝ) := (Icc (0 : ℝ) (n : ℝ)).prod univ
  let JP : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let JC : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ
  let D : Set (Ω × (ℝ × ℝ)) := {p | p.2 ∈ S p.1}
  have hfst : @Measurable ((NNReal × Ω) × ℝ) (NNReal × Ω)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (F.predictable_le_prod S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Ω) × ℝ) ((NNReal × Ω) × ℝ)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  have hE' : MeasurableSet E := by simpa using hpair hE
  have hD : MeasurableSet D := hE'.preimage
    (((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  have hS (w : Ω) : MeasurableSet (S w) := hD.preimage (measurable_const.prodMk measurable_id)
  constructor
  · exact intrinsicJumpGraphCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL D hD
  have hJ (n : ℕ) : MeasurableSet (J n) := measurableSet_Icc.prod MeasurableSet.univ
  have hJP : MeasurableSet JP := measurableSet_Ioi.prod MeasurableSet.univ
  have hJC : MeasurableSet JC := measurableSet_Ici.prod MeasurableSet.univ
  let psi : ℝ → ℝ → Ω → ENNReal := fun t z w => E.indicator (fun _ => (1 : ENNReal)) ((t.toNNReal,w),z)
  have hpsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Ω) × ℝ => psi (z.1.1 : ℝ) z.2 z.1.2) := by
    simpa [psi] using
      (measurable_const.indicator hE : Measurable[F.predictable.prod inferInstance] (E.indicator (fun _ => (1 : ENNReal))))
  have hEval (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : Measurable (fun w => M w T) :=
    measurableOfAEMeasurableOnCompleteMeasureV1 P _
      (intrinsicJumpCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL T hT)
  have hBound := predictableCompensationFromMeasurableRandomMeasureRectanglesV1
    P ν F M hEval hMean hRect psi hpsi
  have eqLeft (m : Measure (ℝ × ℝ)) (w : Ω) (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) :
      (∫⁻ z in T, psi z.1 z.2 w ∂m) = m (S w ∩ T) := by
    change (∫⁻ z in T, (S w).indicator (fun _ => (1 : ENNReal)) z ∂m) = _
    calc
      _ = m.restrict T (S w) := lintegral_indicator_one (hS w)
      _ = _ := Measure.restrict_apply (hS w)
  have region (T : Set ℝ) (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
      Q.restrict (T ×ˢ univ) = ((volume : Measure ℝ).restrict T).prod ν := by
    rw [show Q = ((volume : Measure ℝ).restrict (Ici 0)).prod ν by rfl,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hT,
      Set.inter_eq_left.mpr hT0]
  have eqRight (w : Ω) (T : Set ℝ) (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
      Q (S w ∩ (T ×ˢ univ)) = ∫⁻ t in T, ν {z : ℝ | ((t.toNNReal,w),z) ∈ E} ∂volume := by
    rw [← eqLeft Q w _ (hT.prod MeasurableSet.univ), region T hT hT0]
    have hM : Measurable (fun z : ℝ × ℝ => psi z.1 z.2 w) := measurable_const.indicator (hS w)
    rw [lintegral_prod _ hM.aemeasurable]
    apply lintegral_congr
    intro t
    let V : Set ℝ := {z : ℝ | ((t.toNNReal,w),z) ∈ E}
    have hV : MeasurableSet V := (hS w).preimage (measurable_const.prodMk measurable_id)
    exact lintegral_indicator_one hV
  have hJMon : Monotone J := by
    intro n m hnm p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans (by exact_mod_cast hnm)⟩,hp.2⟩
  have hCov : (⋃ n, J n) = JC := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨hn.1.1, hn.2⟩
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt p.1
      exact ⟨n,⟨⟨h.1,hn.le⟩,h.2⟩⟩
  have hSupp (w : Ω) := intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
    X L w (hmR w) (hmL w) ν hν (S w) (hS w)
  have hMainSub (C : Set (ℝ × ℝ)) (hC : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ C)
      (m : Measure (ℝ × ℝ)) (w : Ω)
      (h : m (S w ∩ (Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ))) = m (S w)) :
      m (S w ∩ C) = m (S w) :=
    le_antisymm (measure_mono inter_subset_left)
      (h ▸ measure_mono (Set.inter_subset_inter_right (S w) hC))
  have hpSub : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ JP := fun _ h => ⟨h.1,trivial⟩
  have hcSub : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ JC := fun _ h => ⟨Set.mem_Ici.mpr (Set.mem_Ioi.mp h.1).le,trivial⟩
  have hApproach (m : Measure (ℝ × ℝ)) (w : Ω) :
      m (S w ∩ JC) = ⨆ n, m (S w ∩ J n) := by
    rw [← hCov, Set.inter_iUnion]
    have hh : Directed (· ⊆ ·) (fun n => S w ∩ J n) :=
      (show Monotone (fun n => S w ∩ J n) from fun i j hij => Set.inter_subset_inter_right _ (hJMon hij)).directed_le
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (setLIntegral_iUnion_of_directed (μ := m) (fun _ : ℝ × ℝ => (1 : ENNReal)) hh)
  have hMcount (n : ℕ) : AEMeasurable (fun w => M w (S w ∩ J n)) P := by
    have hDn : MeasurableSet (D ∩ Prod.snd ⁻¹' J n) := hD.inter ((hJ n).preimage measurable_snd)
    exact intrinsicJumpGraphCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL _ hDn
  have hQcount (n : ℕ) : AEMeasurable (fun w => Q (S w ∩ J n)) P := by
    have hDn : MeasurableSet (D ∩ Prod.snd ⁻¹' J n) := hD.inter ((hJ n).preimage measurable_snd)
    exact (measurable_measure_prodMk_left hDn).aemeasurable
  have hMlim : (∫⁻ w, M w (S w) ∂P) = ⨆ n, ∫⁻ w, M w (S w ∩ J n) ∂P := by
    have he (w : Ω) : M w (S w) = ⨆ n, M w (S w ∩ J n) :=
      (hMainSub JC hcSub (M w) w (hSupp w).1).symm.trans (hApproach (M w) w)
    simp_rw [he]
    exact lintegral_iSup' hMcount (Filter.Eventually.of_forall (fun w i j hij =>
      measure_mono (Set.inter_subset_inter_right (S w) (hJMon hij))))
  have hQlim : (∫⁻ w, Q (S w) ∂P) = ⨆ n, ∫⁻ w, Q (S w ∩ J n) ∂P := by
    have he (w : Ω) : Q (S w) = ⨆ n, Q (S w ∩ J n) :=
      (hMainSub JC hcSub Q w (hSupp w).2).symm.trans (hApproach Q w)
    simp_rw [he]
    exact lintegral_iSup' hQcount (Filter.Eventually.of_forall (fun w i j hij =>
      measure_mono (Set.inter_subset_inter_right (S w) (hJMon hij))))
  have hFinite (n : ℕ) :
      (∫⁻ w, M w (S w ∩ J n) ∂P) = ∫⁻ w, Q (S w ∩ J n) ∂P := by
    calc
      _ = ∫⁻ w, ∫⁻ z in J n, psi z.1 z.2 w ∂M w ∂P :=
        lintegral_congr (fun w => (eqLeft (M w) w (J n) (hJ n)).symm)
      _ = ∫⁻ w, ∫⁻ t : ℝ in Icc (0 : ℝ) (n : ℝ), ∫⁻ z : ℝ, psi t z w ∂ν ∂volume ∂P := by
        simpa only [J, NNReal.coe_natCast] using hBound (n : NNReal)
      _ = _ := by
        apply lintegral_congr; intro w
        rw [show J n = Icc (0 : ℝ) (n : ℝ) ×ˢ univ by rfl,
          eqRight w _ measurableSet_Icc (fun _ h => h.1)]
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        let V : Set ℝ := {z : ℝ | ((t.toNNReal,w),z) ∈ E}
        have hV : MeasurableSet V := (hS w).preimage (measurable_const.prodMk measurable_id)
        exact lintegral_indicator_one hV
  calc
    _ = ∫⁻ w, Q (S w) ∂P := by rw [hMlim,hQlim,iSup_congr hFinite]
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [← hMainSub JP hpSub Q w ((hSupp w).2)]
      exact eqRight w _ measurableSet_Ioi (fun _ h => Set.mem_Ici.mpr (Set.mem_Ioi.mp h).le)

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07 Kyprianou.Ch06 Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft) :
    ∀ x : Real, 0 < x →
      ∀ (At As : Set NNReal) (Au Av Ay : Set Real),
      MeasurableSet At → MeasurableSet As →
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      (∀ u : Real, u ∈ Au → 0 < u) →
      (∀ v : Real, v ∈ Av → 0 ≤ v) →
      (∀ y : Real, y ∈ Ay → 0 ≤ y ∧ y ≤ x) →
      P {omega | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
        let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x omega
        let g := lastMaximumContactBeforeUpcrossing X x omega
        let high := maximumBeforeUpcrossing X x omega
        Kyprianou.Ch05.PassageFinite X lifetime x omega ∧
        (tau - g) ∈ At ∧ g ∈ As ∧
        (X tau omega - x) ∈ Au ∧
        (x - Xleft tau omega) ∈ Av ∧
        (x - high) ∈ Ay} =
      ∫⁻ omega, ∫⁻ u : Real in Set.Ioi 0,
        let t := Real.toNNReal u
        let g := sSup {r : NNReal | r < t ∧ X r omega = Kyprianou.Ch06.runningMaximum X r omega}
        let high := sSup {h : Real | ∃ r : NNReal, r < t ∧ h = X r omega}
        let drawdown := high - Xleft t omega
        if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ drawdown ∧
           (x - high) ∈ Ay ∧ (x - high + drawdown) ∈ Av
        then Pi {z : Real |
           0 < z - (x - high + drawdown) ∧ z - (x - high + drawdown) ∈ Au}
        else 0 ∂volume ∂P := by

  classical
  intro x hx At As Au Av Ay hAt hAs hAuM hAvM hAyM hAu hAv hAy
  let Q := P.completion
  let Xc (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let Lc (t : NNReal) (w : NullMeasurableSpace Omega P) := Xleft t w
  letI : IsProbabilityMeasure Q := ⟨by rw [show Q univ = P univ from P.completion_apply univ]; exact measure_univ⟩
  letI : Q.IsComplete := Measure.completion.isComplete P
  letI : SigmaFinite Pi := sigmaFiniteOfLevySquareIntegrabilityV1 Pi hTriplet.1 hTriplet.2.1
  obtain ⟨hXc,hTripc,hLc⟩ :=
    realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft
  obtain ⟨Y,hY,hTripY,hY0,hRY,hLY,hVersion⟩ :=
    allGoodOriginalLevyVersionWithCanonicalLeftV1 Q Xc Lc b sigma2 Pi hXc hTripc hLc
  let L (t : NNReal) (w : NullMeasurableSpace Omega P) := Function.leftLim (fun r => Y r w) t
  obtain ⟨F,hF,hmY,hmL,hBounds,hG,hH,hLP⟩ :=
    completeNaturalQuintuplePredictableCoordinatesOfGoodLevyV1 Q Y hY hY0 hRY hLY
  have hFnorm : (fun t w => @ite ℝ (t = 0) (LinearOrder.toDecidableEq t 0) 0 (Y t w)) = Y := by
    funext t w
    by_cases ht : t=0
    · subst t; simp [hY0]
    · simp [ht]
  have hF' : Kyprianou.Ch03.IsCompletedNaturalFiltration Q
      (fun t w => @ite ℝ (t = 0) (LinearOrder.toDecidableEq t 0) 0 (Y t w)) F := by
    rw [hFnorm]
    exact hF
  have hL0 (w : NullMeasurableSpace Omega P) : L 0 w = Y 0 w := by
    simp [L,Function.leftLim]
  have hm0 : Measurable (L 0) := by
    rw [show L 0 = Y 0 from funext hL0]
    exact hY.1 0
  have hMean := originalLevyGlobalIntrinsicJumpCountMeanV1 Q Y b sigma2 Pi hY hTripY hRY hLY hL0 hmY hmL
  have hRect (u v : NNReal) (B : Set ℝ) (A : Set (NullMeasurableSpace Omega P))
      (hu : u ≤ v) (hB : MeasurableSet B) (hA : MeasurableSet[F u] A) :
      (∫⁻ w, pathJumpMeasure Y L w (Ioc (u : ℝ) (v : ℝ) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂Q) =
      referenceIntensity Pi (Ioc (u : ℝ) (v : ℝ) ×ˢ B) * Q A := by
    have he : u + (v-u) = v := add_tsub_cancel_of_le hu
    simpa only [he] using completedNaturalOriginalFutureJumpCountMeanV1 Q F Y hY hF'
      hRY hLY hL0 hmY hmL Pi hMean u (v-u) B hB A hA
  have hComp := allPositiveIntrinsicPredictableIndicatorCompensationV1
    Q Y L Pi hTripY.1 F hY.1 hm0 hRY hLY hmY hmL hMean hRect
  have hPath : ∀ᵐ w ∂Q, Y 0 w = 0 ∧ Measurable (fun t => Y t w) ∧
      Measurable (fun t => L t w) ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (L t w))) ∧
      ∀ t, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = Y r w} :=
    Filter.Eventually.of_forall fun w => ⟨hY0 w,hmY w,hmL w,hLY w,hBounds w⟩
  have hPos : Au ⊆ Ioi (0 : ℝ) := fun _ hu => hAu _ hu
  have hAsm := quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
    Q Y L Pi F hPath hG hH hLP hComp x hx At As Au Av Ay hAt hAs hAuM hAvM hAyM hPos
  have hCert := quintupleRectangleAndOccupationPreservedByPathVersionsV1
    Q Pi Xc Lc Y L hVersion hXc.2.1 x hx At As Au Av Ay hAu
  rw [← arbitraryLIntegralPreservedByCompletionV1 P, ← P.completion_apply]
  exact hCert.1.trans (hAsm.trans hCert.2.symm)
