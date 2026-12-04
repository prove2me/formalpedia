-- Prove2me | solution 1 for noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:02:37.495068+00:00
-- url     : https://prove2.me/submissions/4322de60-38c8-43a0-9f96-2d85a3978656

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_c6.hex_c4.Thm_Kyprianou_Ch06_compoundPoissonZeroMarginalLowerBound
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem probabilityProductFirstCylinderV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (S : Set Ω) : (P.prod mu) (Prod.fst ⁻¹' S) = P S := by
  have he : (Prod.fst : Ω × E → Ω) ⁻¹' S = S ×ˢ (univ : Set E) := by ext z; simp
  rw [he,Measure.prod_prod,measure_univ,mul_one]

private theorem probabilityProductFirstAEV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (p : Ω → Prop) :
    (∀ᵐ z ∂(P.prod mu), p z.1) ↔ ∀ᵐ w ∂P, p w := by
  rw [ae_iff,ae_iff]
  change (P.prod mu) (Prod.fst ⁻¹' {w | ¬p w}) = 0 ↔ P {w | ¬p w} = 0
  rw [probabilityProductFirstCylinderV1 P mu]

private theorem realLevyProcessPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (X : NNReal → Ω → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess (P.prod mu) (fun t z => X t z.1) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  refine ⟨fun t => (hm t).comp measurable_fst, ?_, ?_, ?_, ?_⟩
  · exact (probabilityProductFirstAEV1 P mu _).mpr h0
  · intro s t
    have hmap : Measure.map (Prod.fst : Ω × E → Ω) (P.prod mu) = P := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ Prod.fst) _ =
      Measure.map (X t ∘ Prod.fst) _
    rw [← Measure.map_map hDelta measurable_fst,← Measure.map_map (hm t) measurable_fst,hmap]
    exact hS s t
  · intro n times htimes A hA
    have he := hI n times htimes A hA
    simp_rw [← probabilityProductFirstCylinderV1 P mu] at he
    exact he
  · exact (probabilityProductFirstAEV1 P mu _).mpr hPath

open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stoppedInformationLevelIntersectionV1
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (T : Ω → WithTop NNReal)
    (hT : IsStopTime F T)
    (A : Set Ω) (hA : @MeasurableSet Ω (InformationAtStop F T) A) :
    ∀ t : NNReal, @MeasurableSet Ω (F t) (A ∩ {w | T w ≤ (t:WithTop NNReal)}) := by
  let C : Set (Set Ω) := {S | ∀ t : NNReal,
    @MeasurableSet Ω (F t) (S ∩ {w | T w ≤ (t:WithTop NNReal)})}
  change @MeasurableSet Ω (MeasurableSpace.generateFrom C) A at hA
  letI : MeasurableSpace Ω := MeasurableSpace.generateFrom C
  apply MeasurableSpace.generateFrom_induction C
    (fun S _ => ∀ t : NNReal,
      @MeasurableSet Ω (F t) (S ∩ {w | T w ≤ (t:WithTop NNReal)}))
    _ _ _ _ A hA
  · intro S hS _
    exact hS
  · intro t
    simp
  · intro S _ hs t
    let H : Set Ω := {w | T w ≤ (t:WithTop NNReal)}
    have he : Sᶜ ∩ H = H \ (S ∩ H) := by
      ext w
      simp only [mem_inter_iff,mem_compl_iff,mem_diff]
      tauto
    change @MeasurableSet Ω (F t) (Sᶜ ∩ H)
    rw [he]
    exact @MeasurableSet.diff _ (F t) _ _ (hT t) (hs t)
  · intro S _ hs t
    let H : Set Ω := {w | T w ≤ (t:WithTop NNReal)}
    have he : (⋃ n, S n) ∩ H = ⋃ n, S n ∩ H := by
      ext w
      simp [and_assoc,exists_and_right]
    change @MeasurableSet Ω (F t) ((⋃ n, S n) ∩ H)
    rw [he]
    letI : MeasurableSpace Ω := F t
    exact MeasurableSet.iUnion (fun n => hs n t)

private theorem projectedStoppingTimeAndHistorySectionV1
    {Ω E : Type} (F : NNReal → MeasurableSpace Ω) (e₀ : E)
    (T : Ω × E → WithTop NNReal)
    (hT : IsStopTime (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) T) :
    let T₀ (w : Ω) := T (w,e₀)
    (∀ z : Ω × E, T z = T₀ z.1) ∧ IsStopTime F T₀ ∧
      ∀ A : Set (Ω × E),
        @MeasurableSet (Ω × E) (InformationAtStop (fun t => (F t).comap Prod.fst) T) A →
        let A₀ (w : Ω) := (w,e₀) ∈ A
        @MeasurableSet Ω (InformationAtStop F T₀) {w | A₀ w} ∧
          ∀ z : Ω × E, T z ≠ ⊤ → (z ∈ A ↔ A₀ z.1) := by
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × E → Ω)
  let T₀ (w : Ω) := T (w,e₀)
  have hsat (t : NNReal) (z : Ω × E) : (T z ≤ (t:WithTop NNReal)) ↔ T₀ z.1 ≤ (t:WithTop NNReal) := by
    letI : MeasurableSpace Ω := F t
    obtain ⟨S,hS,he⟩ := MeasurableSpace.measurableSet_comap.mp (hT t)
    change z ∈ {v | T v ≤ (t:WithTop NNReal)} ↔
      (z.1,e₀) ∈ {v | T v ≤ (t:WithTop NNReal)}
    rw [← he]
    rfl
  have hs (z : Ω × E) : T z = T₀ z.1 := by
    apply le_antisymm
    · by_cases ht : T₀ z.1 = ⊤
      · rw [ht]; exact le_top
      · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht']
        exact (hsat t z).mpr ht'.symm.le
    · by_cases ht : T z = ⊤
      · rw [ht]; exact le_top
      · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht']
        exact (hsat t z).mp ht'.symm.le
  have hT₀ : IsStopTime F T₀ := by
    intro t
    letI : MeasurableSpace Ω := F t
    obtain ⟨S,hS,he⟩ := MeasurableSpace.measurableSet_comap.mp (hT t)
    have hEq : {w : Ω | T₀ w ≤ (t:WithTop NNReal)} = S := by
      ext w
      change (w,e₀) ∈ {v | T v ≤ (t:WithTop NNReal)} ↔ w ∈ S
      rw [← he]
      rfl
    rwa [hEq]
  refine ⟨hs,hT₀,?_⟩
  intro A hA
  let A₀ : Set Ω := {w | (w,e₀) ∈ A}
  have hLev (t : NNReal) : ∃ S : Set Ω, @MeasurableSet Ω (F t) S ∧
      Prod.fst ⁻¹' S = A ∩ {z | T z ≤ (t:WithTop NNReal)} := by
    letI : MeasurableSpace Ω := F t
    exact MeasurableSpace.measurableSet_comap.mp
      (stoppedInformationLevelIntersectionV1 F' T hT A hA t)
  constructor
  · apply MeasurableSpace.GenerateMeasurable.basic
    intro t
    obtain ⟨S,hS,he⟩ := hLev t
    have hEq : A₀ ∩ {w | T₀ w ≤ (t:WithTop NNReal)} = S := by
      ext w
      change (w,e₀) ∈ A ∩ {z | T z ≤ (t:WithTop NNReal)} ↔ w ∈ S
      rw [← he]
      rfl
    rwa [hEq]
  · intro z hz
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hz
    obtain ⟨S,_,he⟩ := hLev t
    have hh : z ∈ A ∩ {v | T v ≤ (t:WithTop NNReal)} ↔
        (z.1,e₀) ∈ A ∩ {v | T v ≤ (t:WithTop NNReal)} := by rw [← he]; rfl
    have h₂ : T (z.1,e₀) ≤ (t:WithTop NNReal) := (hsat t z).mp ht.symm.le
    simpa only [mem_inter_iff,mem_setOf_eq,ht.symm.le,h₂,and_true] using hh

private theorem localTimeRegenerationPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu] (e₀ : E)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (hReg : LocalTimeRegeneration P F X L) :
    LocalTimeRegeneration (P.prod mu) (fun t => (F t).comap Prod.fst)
      (fun t z => X t z.1) (fun t z => L t z.1) := by
  let X' (t : NNReal) (z : Ω × E) := X t z.1
  let L' (t : NNReal) (z : Ω × E) := L t z.1
  let Q := P.prod mu
  have hCylinder (S : Set Ω) : Q (Prod.fst ⁻¹' S) = P S := by
    have he : (Prod.fst : Ω × E → Ω) ⁻¹' S = S ×ˢ (univ : Set E) := by ext z; simp
    rw [he,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,mul_one]
  intro T hT hBad A hA B hB
  let T₀ (w : Ω) := T (w,e₀)
  let A₀ : Set Ω := {w | (w,e₀) ∈ A}
  obtain ⟨hTimes,hT₀,hHist⟩ := projectedStoppingTimeAndHistorySectionV1 F e₀ T hT
  obtain ⟨hA₀,hSat⟩ := hHist A hA
  have heBad : {z : Ω × E | T z ≠ ⊤ ∧ X' ((T z).untopD 0) z ≠
        runningMaximum X' ((T z).untopD 0) z} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ X ((T₀ w).untopD 0) w ≠
        runningMaximum X ((T₀ w).untopD 0) w} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq]
    have ht : T z = T₀ z.1 := hTimes z
    rw [ht]
    rfl
  have hBad₀ : P {w | T₀ w ≠ ⊤ ∧ X ((T₀ w).untopD 0) w ≠
        runningMaximum X ((T₀ w).untopD 0) w} = 0 := by
    change Q _ = 0 at hBad
    rwa [heBad,hCylinder] at hBad
  have hshift (z : Ω × E) : ShiftedLocalTimeTriple X' L' T z =
      ShiftedLocalTimeTriple X L T₀ z.1 := by
    have ht : T z = T₀ z.1 := hTimes z
    simp only [ShiftedLocalTimeTriple,X',L']
    rw [ht]
    rfl
  have h1 : {z : Ω × E | T z ≠ ⊤ ∧ z ∈ A ∧ ShiftedLocalTimeTriple X' L' T z ∈ B} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ w ∈ A₀ ∧ ShiftedLocalTimeTriple X L T₀ w ∈ B} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq,hshift]
    by_cases hz : T z = ⊤
    · have hz0 : T₀ z.1 = ⊤ := (hTimes z).symm.trans hz
      rw [hz,hz0]
      simp
    · have ha : z ∈ A ↔ z.1 ∈ A₀ := hSat z hz
      have ht : T z = T₀ z.1 := hTimes z
      rw [ht,ha]
  have h2 : {z : Ω × E | T z ≠ ⊤ ∧ z ∈ A} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ w ∈ A₀} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq]
    by_cases hz : T z = ⊤
    · have hz0 : T₀ z.1 = ⊤ := (hTimes z).symm.trans hz
      rw [hz,hz0]
      simp
    · have ha : z ∈ A ↔ z.1 ∈ A₀ := hSat z hz
      have ht : T z = T₀ z.1 := hTimes z
      rw [ht,ha]
  have h3 : {z : Ω × E | OriginalLocalTimeTriple X' L' z ∈ B} =
      Prod.fst ⁻¹' {w : Ω | OriginalLocalTimeTriple X L w ∈ B} := rfl
  change Q {z | T z ≠ ⊤ ∧ z ∈ A ∧ ShiftedLocalTimeTriple X' L' T z ∈ B} =
    Q {z | T z ≠ ⊤ ∧ z ∈ A} * Q {z | OriginalLocalTimeTriple X' L' z ∈ B}
  rw [h1,h2,h3,hCylinder,hCylinder,hCylinder]
  exact hReg T₀ hT₀ hBad₀ A₀ hA₀ B hB

private theorem rightContinuousFiltrationProductProjectionV1
    {Ω E : Type} (F : NNReal → MeasurableSpace Ω) (e₀ : E)
    (hMon : Monotone F) (hRight : IsRightContinuousFiltration F) :
    IsRightContinuousFiltration (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) := by
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × E → Ω)
  intro t
  change F' t = ⨅ u : Ioi t, F' u.val
  apply le_antisymm
  · exact le_iInf (fun u => MeasurableSpace.comap_mono (hMon u.property.le))
  · apply MeasurableSpace.le_def.mpr
    intro S hS
    have hEach (u : Ioi t) : @MeasurableSet (Ω × E) (F' u.val) S :=
      MeasurableSpace.measurableSet_iInf.mp hS u
    let A : Set Ω := {w | (w,e₀) ∈ S}
    have hFact (u : Ioi t) : @MeasurableSet Ω (F u.val) A ∧ Prod.fst ⁻¹' A = S := by
      letI : MeasurableSpace Ω := F u.val
      obtain ⟨B,hB,he⟩ := MeasurableSpace.measurableSet_comap.mp (hEach u)
      have hAB : A = B := by
        ext w
        change (w,e₀) ∈ S ↔ w ∈ B
        rw [← he]
        rfl
      exact ⟨hAB.symm ▸ hB,hAB.symm ▸ he⟩
    have hA : @MeasurableSet Ω (F t) A := by
      rw [hRight t]
      exact MeasurableSpace.measurableSet_iInf.mpr (fun u => (hFact u).1)
    letI : MeasurableSpace Ω := F t
    let u : Ioi t := ⟨t+1,by exact lt_add_of_pos_right t zero_lt_one⟩
    exact MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,(hFact u).2⟩

private theorem admissibleLocalTimePullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu] (e₀ : E)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (h : IsAdmissibleLocalTimeAtMaximum P F X L) :
    IsAdmissibleLocalTimeAtMaximum (P.prod mu) (fun t => (F t).comap Prod.fst)
      (fun t z => X t z.1) (fun t z => L t z.1) := by
  obtain ⟨hF,hRight,hLm,hShape,hNotZero,hReg,hContinuous,hMarked⟩ := h
  have hF' : IsFiltration (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) := by
    exact ⟨fun s t hst => MeasurableSpace.comap_mono (hF.1 hst),
      fun t => (MeasurableSpace.comap_mono (hF.2 t)).trans measurable_fst.comap_le⟩
  refine ⟨hF',rightContinuousFiltrationProductProjectionV1 F e₀ hF.1 hRight,
    fun t s hs => MeasurableSpace.measurableSet_comap.mpr ⟨(L t) ⁻¹' s,hLm t hs,rfl⟩, ?_, ?_,
    localTimeRegenerationPullsBackAlongIndependentProductV1 P mu e₀ F X L hReg, ?_, ?_⟩
  · exact (probabilityProductFirstAEV1 P mu _).mpr hShape
  · obtain ⟨t,ht⟩ := hNotZero
    refine ⟨t,?_⟩
    change 0 < (P.prod mu) (Prod.fst ⁻¹' {w : Ω | L t w ≠ 0})
    rwa [probabilityProductFirstCylinderV1 P mu]
  · intro hr
    have hr₀ : IsRegularFor P X 0 (Ici 0) := by
      change (P.prod mu) (Prod.fst ⁻¹' {w : Ω | firstEntranceTime X 0 (Ici 0) w = 0}) = 1 at hr
      rwa [probabilityProductFirstCylinderV1 P mu] at hr
    exact (probabilityProductFirstAEV1 P mu _).mpr (hContinuous hr₀)
  · intro hi
    have hi₀ : IsIrregularFor P X 0 (Ici 0) := by
      change (P.prod mu) (Prod.fst ⁻¹' {w : Ω | firstEntranceTime X 0 (Ici 0) w = 0}) = 0 at hi
      rwa [probabilityProductFirstCylinderV1 P mu] at hi
    obtain ⟨rate,hRate,marks,hm,hTail,hIID,hInd,hPath⟩ := hMarked hi₀
    refine ⟨rate,hRate,fun i z => marks i z.1,fun i => (hm i).comp measurable_fst,?_,?_,?_,?_⟩
    · intro i t
      have ht := hTail i t
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · intro k A hA
      have ht := hIID k A hA
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · intro k m A B times hA hB
      have ht := hInd k m A B times hA hB
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · exact (probabilityProductFirstAEV1 P mu _).mpr hPath

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem independentExponentialProductClockDiscountedOccupationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 < q) :
    ∃ Q : Measure (Ω × NNReal), IsProbabilityMeasure Q ∧
      Measure.map Prod.fst Q = P ∧
      (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-q * (t:Real)))) ∧
      (∀ (A : Set Ω) (B : Set NNReal), MeasurableSet A → MeasurableSet B →
        Q (A ×ˢ B) = P A * Q {z | z.2 ∈ B}) ∧
      (∀ K : Ω × NNReal → ENNReal, Measurable K →
        (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
          (∫⁻ w : Ω, ∫⁻ t : Real in Ioi 0,
             ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume ∂P)) := by
  let g (t : Real) := ENNReal.ofReal (q * Real.exp (-q*t))
  have hg : Measurable g := by dsimp [g]; fun_prop
  let R := ((volume : Measure Real).restrict (Ioi 0)).withDensity g
  have hR : IsProbabilityMeasure R := by
    constructor
    have h := Kyprianou.Ch04.exercise46ExponentialDensityLaplaceV1 q q 0 hq.le hq le_rfl
    simpa [R,g,ne_of_gt hq] using h
  letI : IsProbabilityMeasure R := hR
  let E := R.map Real.toNNReal
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have hE (t : NNReal) : E (Ioi t) = ENNReal.ofReal (Real.exp (-q*(t:Real))) := by
    have hp : Real.toNNReal ⁻¹' Ioi t = Ioi (t:Real) := by
      ext x
      exact Real.lt_toNNReal_iff_coe_lt
    rw [show E = _ from rfl,Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,hp]
    change (((volume : Measure Real).restrict (Ioi 0)).withDensity g) (Ioi (t:Real)) = _
    rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi t.coe_nonneg)]
    have he : g = fun s => ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-q*s)) := by
      funext x
      exact ENNReal.ofReal_mul hq.le
    rw [he,lintegral_const_mul _ (by fun_prop),
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi q (t:Real) hq,
      ← ENNReal.ofReal_mul hq.le]
    congr 1
    field_simp [ne_of_gt hq]
  let Q := P.prod E
  have hQ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  refine ⟨Q,hQ,?_,?_,?_,?_⟩
  · simp [Q,Measure.map_fst_prod]
  · intro t
    have he : {z : Ω × NNReal | t < z.2} = (univ : Set Ω) ×ˢ Ioi t := by ext z; simp
    rw [he,show Q = P.prod E from rfl,Measure.prod_prod,measure_univ,one_mul,hE]
  · intro A B _ _
    have he : {z : Ω × NNReal | z.2 ∈ B} = (univ : Set Ω) ×ˢ B := by ext z; simp
    rw [he,show Q = P.prod E from rfl,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
  · intro K hK
    rw [show Q = P.prod E from rfl,lintegral_prod _ hK.aemeasurable]
    have he (w : Ω) : (∫⁻ e : NNReal, K (w,e) ∂E) =
        ENNReal.ofReal q * ∫⁻ t : Real in Ioi 0,
          ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume := by
      have hKw : Measurable (fun e : NNReal => K (w,e)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      have hKwt : Measurable (fun t : Real => K (w,Real.toNNReal t)) :=
        hKw.comp measurable_real_toNNReal
      rw [show E = _ from rfl,lintegral_map hKw measurable_real_toNNReal,
        show R = _ from rfl,lintegral_withDensity_eq_lintegral_mul _ hg hKwt]
      have heq : (fun t : Real => (g * fun t => K (w,Real.toNNReal t)) t) =
          fun t => ENNReal.ofReal q * (ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t)) := by
        funext t
        simp only [Pi.mul_apply,g,ENNReal.ofReal_mul hq.le,mul_assoc]
      rw [heq]
      have hm : Measurable (fun t : Real => ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t)) :=
        ((by fun_prop : Measurable (fun t : Real => ENNReal.ofReal (Real.exp (-q*t)))).mul hKwt)
      exact lintegral_const_mul _ hm
    simp_rw [he]
    have hm : Measurable (fun w : Ω => ∫⁻ t : Real in Ioi 0,
        ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume) := by
      apply Measurable.lintegral_prod_right
      exact ((by fun_prop : Measurable (fun p : Ω × Real => ENNReal.ofReal
        (Real.exp (-q*p.2))))).mul (hK.comp (measurable_fst.prodMk
          (measurable_real_toNNReal.comp measurable_snd)))
    rw [lintegral_const_mul _ hm]

open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem noncompoundLevyProcessPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (mu : Measure E) [IsProbabilityMeasure mu]
    (X : NNReal → Ω → Real) (hX : IsRealLevyProcess P X)
    (hNon : ¬ IsCompoundPoissonProcess P X) :
    ¬ IsCompoundPoissonProcess (P.prod mu) (fun t z => X t z.1) := by
  intro h
  let V := (volume : Measure Real).restrict (Ioi 0)
  have hV : V ≠ 0 := by
    intro hzero
    have he : V (Ioc (0:Real) 1) = 1 := by
      rw [show V = _ from rfl,Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (fun _ hx => hx.1),Real.volume_Ioc]
      norm_num
    rw [hzero] at he
    simp at he
  letI : NeZero V := ⟨hV⟩
  have hAE : ∀ᵐ r ∂V, P {w | X r.toNNReal w = 0} = 0 :=
    Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNon 0
  obtain ⟨s,hs⟩ := hAE.exists
  obtain ⟨r,hr⟩ := compoundPoissonZeroMarginalLowerBound (P.prod mu) (fun t z => X t z.1) h
  have hc : {z : Ω × E | X s.toNNReal z.1 = 0} =
      {w : Ω | X s.toNNReal w = 0} ×ˢ (univ : Set E) := by
    ext z
    simp
  have hh := hr s.toNNReal
  change ENNReal.ofReal (Real.exp (-(r:Real)*(s.toNNReal:Real))) ≤
    (P.prod mu) {z : Ω × E | X s.toNNReal z.1 = 0} at hh
  rw [hc,Measure.prod_prod,measure_univ,mul_one,hs] at hh
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) hh

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 < q)
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → Real) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hNon : ¬ IsCompoundPoissonProcess P X)
    (hU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hD : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown) :
    ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
      let X' (t : NNReal) (z : Ω × NNReal) := X t z.1
      IsRealLevyProcess Q X' ∧ ¬ IsCompoundPoissonProcess Q X' ∧
      IsAdmissibleLocalTimeAtMaximum Q F' X' (fun t z => Lup t z.1) ∧
      IsAdmissibleLocalTimeAtMaximum Q F' (fun t z => -X' t z) (fun t z => Ldown t z.1) ∧
      (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-q*(t:Real)))) ∧
      (∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        Q {z | z.2 ∈ B ∧ ∀ i, X' (times i) z ∈ A i} =
          Q {z | z.2 ∈ B} * Q {z | ∀ i, X' (times i) z ∈ A i}) ∧
      (∀ f : Ω → ℂ, (∫ z, f z.1 ∂Q) = ∫ w, f w ∂P) ∧
      (∀ K : Ω × NNReal → ENNReal, Measurable K →
        (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
          (∫⁻ w : Ω, ∫⁻ t : Real in Ioi 0,
             ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume ∂P)) := by
  obtain ⟨Q,hQ,_,hTail,hInd,hFub⟩ := independentExponentialProductClockDiscountedOccupationV1 P q hq
  letI : IsProbabilityMeasure Q := hQ
  let mu := Q.map Prod.snd
  haveI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have heq : P.prod mu = Q := by
    apply Measure.prod_eq
    intro A B hA hB
    rw [hInd A B hA hB]
    congr 1
    exact (Measure.map_apply measurable_snd hB).symm
  refine ⟨mu,inferInstance,
    realLevyProcessPullsBackAlongIndependentProductV1 P mu X hX,
    noncompoundLevyProcessPullsBackAlongIndependentProductV1 P mu X hX hNon,
    admissibleLocalTimePullsBackAlongIndependentProductV1 P mu 0 F X Lup hU,
    admissibleLocalTimePullsBackAlongIndependentProductV1 P mu 0 F
      (fun t w => -X t w) Ldown hD,?_,?_,?_,?_⟩
  · intro t
    rw [heq]
    exact hTail t
  · intro m times A B hA hB
    rw [heq]
    let S : Set Ω := {w | ∀ i, X (times i) w ∈ A i}
    have hS : MeasurableSet S := by
      have he : S = ⋂ i, (X (times i)) ⁻¹' A i := by ext w; simp [S]
      rw [he]
      exact MeasurableSet.iInter (fun i => hX.1 _ (hA i))
    have hSet : {z : Ω × NNReal | z.2 ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} = S ×ˢ B := by
      ext z
      simp only [mem_setOf_eq,mem_prod,S,and_comm]
    have hFirst : Q {z | ∀ i, X (times i) z.1 ∈ A i} = P S := by
      rw [← heq]
      exact probabilityProductFirstCylinderV1 P mu S
    rw [hSet,hInd S B hS hB,hFirst,mul_comm]
  · intro f
    rw [integral_fun_fst]
    simp [Measure.real]
  · intro K hK
    rw [heq]
    exact hFub K hK
