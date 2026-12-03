-- Prove2me | solution 1 for markedClockRestartTripleLawWithOvershootV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:53:57.454382+00:00
-- url     : https://prove2.me/submissions/3bbdc72a-8d15-44fa-aee5-d550b112f4d8

import Theorems.hex_ba.hex_19.Thm_markedRawContactAndRestartDecoderV8
import Theorems.hex_58.hex_26.Thm_jointEncodedRestartLawOfMarkedClockV8
import Theorems.hex_a4.hex_1e.Thm_originalMarkedClockEncodedProductLawV8
import Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_83.hex_8d.Thm_markedClockRestartGeometry
import Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
import Mathlib.Probability.Independence.Process.Basic
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Mathlib.Probability.Independence.InfinitePi
import Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
import Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_d5.hex_a1.Thm_markedChronologicalContactShiftedPathLawV8
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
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
    (hIrregular : IsIrregularFor P X 0 (Set.Ici (0 : Real))) :
    ∀ (s : NNReal) (A : Set (NNReal → ℝ × ℝ × NNReal)),
      MeasurableSet A →
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (fun t =>
          (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
            X ((excursionInverseClockV2 L s w).untopD 0) w, (0 : ℝ),
           L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) ∈ A} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w} *
        P {w | (fun t => (X t w, (0 : ℝ), L t w)) ∈ A} := by
  classical
  intro s A hA
  have hMarked := hLocal.2.2.2.2.2.2.2 hIrregular
  obtain ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩ := hMarked
  obtain ⟨hIID,hInd⟩ := Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence P M X hM hX.1 hPrefix hRect
  obtain ⟨H,G,hHm,hGm,hH,hG⟩ := markedRawContactAndRestartDecoderV8 P F X L hX hLocal hComplete
    ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩
  let path (w : Omega) := fun t => X t w
  let times (w : Omega) (n : Nat) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})
  let μ := Measure.map path P
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hp.aemeasurable
  let ν := Measure.map (M 0) P
  have hν (n : Nat) : Measure.map (M n) P = ν := by
    letI : IsProbabilityMeasure (Measure.map (M n) P) := Measure.isProbabilityMeasure_map (hM n).aemeasurable
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hM 0).aemeasurable
    apply Measure.ext_of_Iic
    intro u
    rw [← Set.compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,measure_univ,
      show ν = Measure.map (M 0) P from rfl,
      Measure.map_apply (hM n) measurableSet_Ioi,Measure.map_apply (hM 0) measurableSet_Ioi]
    change 1 - P {w | u < M n w} = 1 - P {w | u < M 0 w}
    rw [hExp,hExp]
  let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
  have hv (n : Nat) : MeasurableSet (live n) :=
    (measurableSet_eq_fun ((measurable_pi_apply n).comp hHm) measurable_const).compl
  have hLaw (n : Nat) : Measure.map (G n ∘ path) (P.restrict (path ⁻¹' live n)) =
      P (path ⁻¹' live n) • μ := by
    ext B hB
    rw [Measure.map_apply ((hGm n).comp hp) hB,Measure.restrict_apply (((hGm n).comp hp) hB),
      Measure.smul_apply,smul_eq_mul,show μ = Measure.map path P from rfl,Measure.map_apply hp hB]
    have hLeft : P ((G n ∘ path) ⁻¹' B ∩ path ⁻¹' live n) =
        P {w | times w n ≠ ⊤ ∧
          (fun t => X ((times w n).untopD 0+t) w-X ((times w n).untopD 0) w) ∈ B} := by
      apply measure_congr
      filter_upwards [hH,hG] with w hh hg
      apply propext
      change (G n (path w) ∈ B ∧ H (path w) n ≠ ⊤) ↔ _
      have he : G n (path w) =
          (fun t => X ((times w n).untopD 0+t) w-X ((times w n).untopD 0) w) := by
        funext t
        rw [hg n t,show H (path w) n = times w n from hh n]
      rw [he,show H (path w) n = times w n from hh n]
      exact and_comm
    have hRight : P (path ⁻¹' live n) = P {w | times w n ≠ ⊤} := by
      apply measure_congr
      filter_upwards [hH] with w hw
      apply propext
      change (H (path w) n ≠ ⊤) ↔ times w n ≠ ⊤
      rw [show H (path w) n = times w n from hw n]
    rw [hLeft,hRight]
    exact markedChronologicalContactShiftedPathLawV8 P F X L hX hLocal hComplete
      ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩ n B hB
  let pre (n : Nat) (w : Omega) := ∑ j ∈ Finset.range n, M j w
  let D (n : Nat) : Set Omega := {w | path w ∈ live n ∧ pre n w ≤ s ∧ s < pre (n+1) w}
  let W := ⋃ n, D n
  obtain ⟨enc,hemp,henc,hDist⟩ := jointEncodedRestartLawOfMarkedClockV8 P M X hM hX.1 hIID hInd
    ν hν rate hExp live hv G hGm μ hLaw s
  let orig (w : Omega) := (M 0 w,path w,fun j => M (1+j) w)
  have ho : Measurable orig := (hM 0).prodMk (hp.prodMk
    (measurable_pi_lambda _ (fun j => hM (1+j))))
  have hOrig := originalMarkedClockEncodedProductLawV8 P M X hM hX.1 hIID hInd ν hν
  change Measure.map orig P = ν.prod (μ.prod (Measure.map (fun w j => M j w) P)) at hOrig
  change Measure.map enc (P.restrict W) =
      (P W) • (ν.prod (μ.prod (Measure.map (fun w j => M j w) P))) at hDist
  rw [← hOrig] at hDist

  let C (w : Omega) : Set NNReal := {t | X t w = runningMaximum X t w}
  have hClock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by ext u; simp [C,and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  have hStage : ∀ᵐ w ∂P, ∀ n, pre n w ≤ s → s < pre (n+1) w →
      excursionInverseClockV2 L s w = H (path w) n := by
    filter_upwards [hH,hClock] with w hh hc
    intro n hlo hhi
    rw [show H (path w) n = times w n from hh n]
    exact Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
      (fun t => (C w ∩ Ioc 0 t).ncard) (fun j => M j w) (fun t => (hc t).2) s n hlo hhi
  have hW : ∀ᵐ w ∂P, w ∈ W ↔ (s : WithTop NNReal) < totalLocalTimeV2 L w := by
    filter_upwards [hClock,hStage] with w hc hs
    constructor
    · intro hw
      obtain ⟨n,hf,hlo,hhi⟩ := Set.mem_iUnion.mp hw
      have hFin : excursionInverseClockV2 L s w ≠ ⊤ := (hs n hlo hhi).trans_ne hf
      by_contra! hn
      have he : {u : NNReal | s < L u w} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hle := le_iSup (fun u => (L u w : WithTop NNReal)) u
        exact (not_lt_of_ge (WithTop.coe_le_coe.mp (hle.trans hn))) hu
      exact hFin (by unfold excursionInverseClockV2; rw [he,Set.image_empty,sInf_empty])
    · intro hlive
      obtain ⟨t,ht⟩ := lt_iSup_iff.mp hlive
      have ht' := WithTop.coe_lt_coe.mp ht
      have hex : ∃ n, s < pre (n+1) w := by
        refine ⟨(C w ∩ Ioc 0 t).ncard,?_⟩
        change s < ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w
        rw [← (hc t).2]
        exact ht'
      let n := Nat.find hex
      have hhi : s < pre (n+1) w := Nat.find_spec hex
      have hlo : pre n w ≤ s := by
        cases hn : n with
        | zero => simp [pre]
        | succ k =>
          change Nat.find hex = k+1 at hn
          have hlt : k < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self k
          exact le_of_not_gt (Nat.find_min hex hlt)
      have hFin : excursionInverseClockV2 L s w ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t,ht',rfl⟩)
      have hh : H (path w) n ≠ ⊤ := (hs n hlo hhi).symm.trans_ne hFin
      exact Set.mem_iUnion.mpr ⟨n,hh,hlo,hhi⟩
  have hMeasW : MeasurableSet W :=
    MeasurableSet.iUnion fun n => (hp (hv n)).inter
      ((measurableSet_le (Finset.measurable_sum _ fun j _ => hM j) measurable_const).inter
        (measurableSet_lt (α := NNReal) measurable_const (Finset.measurable_sum _ fun j _ => hM j)))

  let Z := NNReal × ((NNReal → ℝ) × (Nat → NNReal))
  let Pack (z : Z) (i : Sum NNReal Nat) : ℝ :=
    Sum.elim z.2.1 (fun j => (z.2.2 j : ℝ)) i
  have hPack : Measurable Pack := by
    apply measurable_pi_lambda
    rintro (t | j)
    · exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    · exact ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).coe_nnreal_real
  let ρ := Measure.map (Pack ∘ orig) P
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (hPack.comp ho).aemeasurable
  obtain ⟨O,hO,hOgood⟩ := markedClockCanonicalTriple ρ
  have hEncLaw : Measure.map enc (P.restrict W) = P W • Measure.map orig P := by
    first | exact hDist | simpa only [← hOrig] using hDist
  have hPackLaw : Measure.map (Pack ∘ enc) (P.restrict W) = P W • ρ := by
    rw [← Measure.map_map hPack hemp,hEncLaw,Measure.map_smul,Measure.map_map hPack ho]
  have hGoodOrig := ae_of_ae_map (hPack.comp ho).aemeasurable hOgood
  have hGoodEnc := ae_of_ae_map (hPack.comp hemp).aemeasurable
    (show ∀ᵐ p ∂(Measure.map (Pack ∘ enc) (P.restrict W)), _ from by
      rw [hPackLaw]
      apply ae_iff.mpr
      rw [Measure.smul_apply,smul_eq_mul,ae_iff.mp hOgood,mul_zero])
  have hGoodEnc' := (ae_restrict_iff' hMeasW).mp hGoodEnc
  let dec (z : Z) (t : NNReal) : ℝ × ℝ × NNReal :=
    (z.2.1 t, 0, z.1 + (O (Pack z) t).2.2)
  have hdec : Measurable dec := by
    apply measurable_pi_lambda
    intro t
    exact ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_const.prodMk (measurable_fst.add
        ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply t).comp (hO.comp hPack)))))
  have hCad (w : Omega) (hx : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds a)))
      (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  let S (x : NNReal → ℝ) (t : NNReal) : Set NNReal :=
    {u | 0 < u ∧ u ≤ t ∧ x u = sSup (x '' Icc 0 u)}
  have hSetX (w : Omega) (t : NNReal) : S (path w) t = C w ∩ Ioc 0 t := by
    ext u; simp [S,path,C,runningMaximum,and_assoc,and_left_comm,and_comm]
  have hOEq : ∀ᵐ w ∂P, dec (orig w) = (fun t => (X t w,(0:ℝ),L t w)) := by
    filter_upwards [hGoodOrig,hX.2.2.2.2,hClock] with w ho' hx hc
    have hLoc := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C w)
      (fun t => (hc t).1) (fun _ => 0)).2.2.2.2
    have hRight (t : NNReal) : ∀ᶠ u in nhdsWithin t (Ici t),
        (S (path w) u).ncard = (S (path w) t).ncard := by
      filter_upwards [hLoc t] with u hu
      simpa only [hSetX] using hu.1
    have hO' := ho' (fun t => (hx t).1) (hCad w hx)
      (fun t => by change (S (path w) t).Finite; rw [hSetX]; exact (hc t).1) hRight
    funext t
    have hOt := congrArg (fun z : ℝ × ℝ × NNReal => z.2.2) (hO' t)
    change (O (Pack (orig w)) t).2.2 =
      ∑ i ∈ Finset.range (S (path w) t).ncard, ((M (1+i) w : ℝ)).toNNReal at hOt
    change (X t w, (0 : ℝ), M 0 w + (O (Pack (orig w)) t).2.2) = _
    rw [hOt,hSetX,(hc t).2]
    simp only [Real.toNNReal_coe]
    rw [Finset.sum_range_succ']
    congr 2
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show j+1 = 1+j by omega]


  have hSEq : ∀ᵐ w ∂P, w ∈ W →
      dec (enc w) = (fun t =>
        (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
          X ((excursionInverseClockV2 L s w).untopD 0) w,(0:ℝ),
         L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) := by
    filter_upwards [hGoodEnc',hX.2.2.2.2,hClock,hStage,hG,hH] with w hg hx hCk hSt hGG hHH
    intro hw
    obtain ⟨n,hf,hlo,hhi⟩ := Set.mem_iUnion.mp hw
    let U := (excursionInverseClockV2 L s w).untopD 0
    have hIdx : excursionInverseClockV2 L s w = H (path w) n := hSt n hlo hhi
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
    have hU : (u : WithTop NNReal) = excursionInverseClockV2 L s w := hu.trans hIdx.symm
    have hU' : U = u := by rw [show U = (excursionInverseClockV2 L s w).untopD 0 from rfl,
      ← hU,WithTop.untopD_coe]
    obtain ⟨hct,hCard,hClockShift⟩ := Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
      L w (C w) (fun t => (hCk t).1) (fun j => M j w) (fun t => (hCk t).2)
        s u n hlo hhi hU.symm
    have hCon : X u w = runningMaximum X u w := by
      rcases hct with ⟨_,rfl⟩ | ⟨_,_,h⟩
      · simp [runningMaximum]
      · exact h
    let y (t : NNReal) := X (u+t) w-X u w
    have hGeq : G n (path w) = y := by
      funext t
      rw [hGG n t,← hu,WithTop.untopD_coe]
    obtain ⟨hrc,hBdy,hfy,hRightY,hAdd,_⟩ := markedClockRestartGeometry (path w) u
      (fun t => (hx t).1) (hCad w hx) hCon
      (fun t => by change (S (path w) t).Finite; rw [hSetX]; exact (hCk t).1)
    have hCardEq (t : NNReal) :
        ({r : NNReal | 0 < r ∧ r ≤ t ∧ u+r ∈ C w}).ncard = (S y t).ncard := by
      have hh := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity (C w)
        (fun t => (hCk t).1) u t
      have hh' : (C w ∩ Ioc 0 (u+t)).ncard = (C w ∩ Ioc 0 u).ncard + (S y t).ncard := by
        have hh2 := hAdd t
        change (S (path w) (u+t)).ncard = (S (path w) u).ncard + (S y t).ncard at hh2
        simpa only [hSetX] using hh2
      exact Nat.add_left_cancel (hh.symm.trans hh')
    have hE : enc w = (pre (n+1) w-s,y,fun j => M (n+1+j) w) := by
      have h := henc n w (show w ∈ D n from ⟨hf,hlo,hhi⟩)
      rw [hGeq] at h
      exact h
    have hg' := hg hw
    simp only [Function.comp_apply] at hg'
    rw [hE] at hg'
    have hO' := hg' hrc hBdy hfy hRightY
    funext t
    have hOt := congrArg (fun z : ℝ × ℝ × NNReal => z.2.2) (hO' t)
    change (O (Pack (pre (n+1) w-s,y,fun j => M (n+1+j) w)) t).2.2 =
      ∑ i ∈ Finset.range (S y t).ncard, ((M (n+1+i) w : ℝ)).toNNReal at hOt
    change dec (enc w) t = (X (U+t) w-X U w,(0:ℝ),L (U+t) w-s)
    rw [hE,hU']
    change (y t,(0:ℝ),pre (n+1) w-s+(O (Pack (pre (n+1) w-s,y,fun j => M (n+1+j) w)) t).2.2) =
      (y t,(0:ℝ),L (u+t) w-s)
    rw [hOt,← hCardEq t,hClockShift t]
    simp only [Real.toNNReal_coe,pre]
  let B := dec ⁻¹' A
  have hB : MeasurableSet B := hdec hA
  have hLawTest := congrArg (fun m : Measure Z => m B) hEncLaw
  change (Measure.map enc (P.restrict W)) B = (P W • Measure.map orig P) B at hLawTest
  rw [Measure.map_apply hemp hB,Measure.restrict_apply (hemp hB),Measure.smul_apply,smul_eq_mul,
    Measure.map_apply ho hB] at hLawTest
  have hLft : P (enc ⁻¹' B ∩ W) =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (fun t =>
          (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
            X ((excursionInverseClockV2 L s w).untopD 0) w,(0:ℝ),
            L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) ∈ A} := by
    apply measure_congr
    filter_upwards [hSEq,hW] with w hg hw
    apply propext
    change (dec (enc w) ∈ A ∧ w ∈ W) ↔ _
    constructor
    · rintro ⟨hb,hlive⟩
      rw [hg hlive] at hb
      exact ⟨hw.mp hlive,hb⟩
    · rintro ⟨hlive,hb⟩
      have h := hw.mpr hlive
      exact ⟨(hg h).symm ▸ hb,h⟩
  have hMass : P W = P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w} := by
    apply measure_congr
    filter_upwards [hW] with w hw
    exact propext hw
  have hRgt : P (orig ⁻¹' B) = P {w | (fun t => (X t w,(0:ℝ),L t w)) ∈ A} := by
    apply measure_congr
    filter_upwards [hOEq] with w hw
    apply propext
    change dec (orig w) ∈ A ↔ (fun t => (X t w,(0:ℝ),L t w)) ∈ A
    rw [hw]
  rw [hLft,hMass,hRgt] at hLawTest
  exact hLawTest

