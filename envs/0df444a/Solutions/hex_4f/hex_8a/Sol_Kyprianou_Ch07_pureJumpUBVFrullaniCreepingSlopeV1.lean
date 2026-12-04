-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:55:44.599489+00:00
-- url     : https://prove2.me/submissions/cee838b9-242f-4a5f-b86f-8a61bb11e2af

import Mathlib
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Theorems.hex_6e.hex_02.Thm_Kyprianou_Ch07_killedJointLaplaceExponentDiscountBoundsV1
import Theorems.hex_e1.hex_92.Thm_Kyprianou_Ch07_realLevyUnitDiscountPositiveLaplaceTestIntegrableV1
import Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
                     
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
                                                 
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_cc.hex_af.Thm_killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false


private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]



private theorem completeSpaceFrullaniCreepingSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    let g := (fun q t : ℝ => ∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P)
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * g q t / t) (Ioi 0)) ∧
      Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t) / q) atTop (𝓝 d) ∧
      ((0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) ↔ 0 < d) := by
  dsimp only
  classical
  let Y (t : NNReal) (w : Ω) := -X t w
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨G,L,D,hNat,hL,hD'⟩ :=
    simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 P X hX hU hD
  let F (t : NNReal) : MeasurableSpace Ω := G t
  have hC (t : NNReal) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    change MeasurableSet[G t] A
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
  have hA (t : NNReal) : Measurable[F t] (X t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P
      (fun t w => if t = 0 then 0 else X t w) G hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P (X 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P)]
          apply measure_congr
          filter_upwards [hX.2.1] with w hw
          apply propext
          change (¬ X 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hC 0 _ hn).compl
      · apply hC 0
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hX.2.1] with w hw
        apply propext
        change X 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [F,ht] using h
  have hI := completedNaturalFiltrationFutureRectanglesV1 P G X hX hNat
  obtain ⟨κ,hκ,hCont,hDiff⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hL
  obtain ⟨K,hK,hCont',hDiff'⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F Y D hY hD'
  have hκ' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let tau := inverseLocalTime L r w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((r : ℝ) : ℂ) * κ a b) := by
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hκ a b ha hb r
  have hK' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let tau := inverseLocalTime D r w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum Y (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((r : ℝ) : ℂ) * K a b) := by
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK a b ha hb r
  obtain ⟨η,d,ν,Φ,htr,hΦ⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P X F L κ hX hL hC hA hI hκ'
  obtain ⟨mu,hmu,hXq,hNCq,hLq,hDq,hLaw,hInd,hIntq,_⟩ :=
    noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1 P 1 zero_lt_one F X L D hX hNC hL hD'
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let Xq (t : NNReal) (z : Ω × NNReal) := X t z.1
  let Fq (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
  let Lq (t : NNReal) (z : Ω × NNReal) := L t z.1
  let Dq (t : NNReal) (z : Ω × NNReal) := D t z.1
  have hψq (t : NNReal) (θ : ℝ) :
      (∫ z, Complex.exp (Complex.I*((θ*Xq t z:ℝ):ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) :=
    (hIntq _).trans (hψ t θ)
  have hκq (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let tau := inverseLocalTime Lq r z
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum Xq (tau.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-((r : ℝ) : ℂ) * κ a b) :=
    (hIntq _).trans (hκ' a b ha hb r)
  have hKq (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let tau := inverseLocalTime Dq r z
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum (fun t v => -Xq t v) (tau.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-((r : ℝ) : ℂ) * K a b) :=
    (hIntq _).trans (hK' a b ha hb r)
  have hWH := Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2 Q Xq Fq Lq Dq Prod.snd 1 ψ κ K
    zero_lt_one hXq hNCq hLq hDq measurable_snd hLaw hInd hψq hκq hKq
    (fun a ha => hDiff a ha.le) (fun a ha => hDiff' a ha.le) hCont hCont'
  obtain ⟨c,e,hc,he,hFrU,_,_,_⟩ := hWH.2.2.2.2.2.2.2
  let g (q t : ℝ) := ∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P
  let J (q : ℝ) := ∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t
  have hFr (q : ℝ) (hq : 0 ≤ q) :
      κ 1 (q:ℂ) = ((c * Real.exp (J q) : ℝ):ℂ) := by
    rw [hFrU 1 (q:ℂ) (by simp) (by simpa using hq)]
    have hcast (t x : ℝ) :
        (if 0 < x then (Complex.exp (↑(-t) : ℂ) -
          Complex.exp (-(1 * (t:ℂ)) - (q:ℂ) * (x:ℂ))) / (t:ℂ) else 0) =
        ((Real.exp (-t)/t * (if 0 < x then 1-Real.exp (-q*x) else 0) : ℝ):ℂ) := by
      by_cases hx : 0 < x
      · simp only [hx,if_true,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
          Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg,one_mul]
        rw [show -(t:ℂ) - (q:ℂ)*(x:ℂ) = -(t:ℂ) + (-(q:ℂ)*(x:ℂ)) by ring, Complex.exp_add]
        ring
      · simp [hx]
    have hInner (t : ℝ) :
        (∫ z : Ω × NNReal,
          if 0 < Xq t.toNNReal z then
            (Complex.exp (↑(-t) : ℂ) - Complex.exp
              (-(1 * (t:ℂ)) - (q:ℂ) * (Xq t.toNNReal z:ℂ))) / (t:ℂ) else 0 ∂Q) =
          ((Real.exp (-t) * g q t / t : ℝ):ℂ) := by
      calc
        _ = ∫ w : Ω,
          (if 0 < X t.toNNReal w then
            (Complex.exp (↑(-t) : ℂ) - Complex.exp
              (-(1 * (t:ℂ)) - (q:ℂ) * (X t.toNNReal w:ℂ))) / (t:ℂ) else 0) ∂P :=
          hIntq _
        _ = _ := by
          simp_rw [hcast]
          rw [integral_complex_ofReal,integral_const_mul]
          congr 1
          dsimp [g]
          ring
    have hOuter : (∫ t in Ioi (0:ℝ), ∫ z : Ω × NNReal,
        if 0 < Xq t.toNNReal z then
          (Complex.exp (↑(-t) : ℂ) - Complex.exp
            (-(1 * (t:ℂ)) - (q:ℂ) * (Xq t.toNNReal z:ℂ))) / (t:ℂ) else 0 ∂Q) =
        (J q:ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall hInner)
    rw [hOuter,Complex.ofReal_mul,Complex.ofReal_exp]
  have hLm (t : NNReal) : Measurable (L t) := (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  have hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w) := by
    filter_upwards [hL.2.2.2.1] with w hw
    exact hw.2.1
  obtain ⟨I,H,W,hIm,hHm,hWm,hIH,_,_⟩ :=
    actualBivariateLadderKernelMeasurableV1 P X L hX hLm hMono
  let alive (r : ℝ) : Set Ω := {w | I (r,w) ≠ ⊤}
  have hPair (r : ℝ) : Measurable (fun w : Ω => H (r,w)) :=
    hHm.comp (measurable_const.prodMk measurable_id)
  have hAlive (r : ℝ) : MeasurableSet (alive r) :=
    (measurableSet_eq_fun (hIm.comp (measurable_const.prodMk measurable_id)) measurable_const).compl
  have hNonneg (q r : ℝ) (hq : 0 ≤ q) :
      ∀ᵐ w ∂P, 0 ≤ (H (r,w)).1 ∧ 0 ≤ q * (H (r,w)).2 := by
    filter_upwards [hIH,realLevyRunningMaximumPathwiseControlsV1 P X hX] with w hw hmax
    rw [(hw r).2]
    exact ⟨NNReal.coe_nonneg _,mul_nonneg hq (hmax.2.2.2.1 _)⟩
  have hReal (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) (hr : 0 < r)
      (hRe : κ (a:ℂ) (b:ℂ) = (((κ (a:ℂ) (b:ℂ)).re):ℂ)) :
      (∫ w, if w ∈ alive r then Real.exp (-a*(H (r,w)).1-b*(H (r,w)).2) else 0 ∂P) =
        Real.exp (-r*(κ (a:ℂ) (b:ℂ)).re) := by
    have hh := hκ' (a:ℂ) (b:ℂ) (by simpa using ha) (by simpa using hb) r.toNNReal
    have hEq : (∫ w, let tau := inverseLocalTime L r.toNNReal w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-(a:ℂ) * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            (b:ℂ) * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
        ((∫ w, if w ∈ alive r then Real.exp (-a*(H (r,w)).1-b*(H (r,w)).2) else 0 ∂P : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hIH] with w hw
      rcases hw r with ⟨hi,hh⟩
      have hmem : w ∈ alive r ↔ inverseLocalTime L r.toNNReal w ≠ ⊤ := by
        change I (r,w) ≠ ⊤ ↔ _
        rw [hi]
      by_cases ht : inverseLocalTime L r.toNNReal w = ⊤
      · have hn : w ∉ alive r := fun hm => (hmem.mp hm) ht
        simp only [ht,if_true,if_neg hn,Complex.ofReal_zero]
      · have hp : w ∈ alive r := hmem.mpr ht
        simp only [ht,if_false,if_pos hp,hh,Complex.ofReal_exp,
          Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
    rw [hEq,hRe,Real.coe_toNNReal _ hr.le] at hh
    have he : Complex.exp (-(r:ℂ) * (((κ (a:ℂ) (b:ℂ)).re):ℂ)) =
        ((Real.exp (-r*(κ (a:ℂ) (b:ℂ)).re)):ℂ) := by
      simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    rw [he] at hh
    exact_mod_cast hh
  have hRe0 (q : ℝ) (hq : 0 ≤ q) : κ 0 (q:ℂ) = (((κ 0 (q:ℂ)).re):ℂ) := by
    rw [hΦ q hq]
    simp
  have hRe1 (q : ℝ) (hq : 0 ≤ q) : κ 1 (q:ℂ) = (((κ 1 (q:ℂ)).re):ℂ) := by
    rw [hFr q hq]
    simp
  have hBounds (q : ℝ) (hq : 0 ≤ q) :
      (κ 0 (q:ℂ)).re ≤ (κ 1 (q:ℂ)).re ∧
      (κ 1 (q:ℂ)).re ≤ (κ 0 (q:ℂ)).re + (κ 1 0).re := by
    apply Kyprianou.Ch07.killedJointLaplaceExponentDiscountBoundsV1 P
      (fun r w => (H (r,w)).1) (fun r w => q * (H (r,w)).2) alive
    · exact fun r _ => hNonneg q r hq
    · exact fun r _ => ⟨hAlive r,(hPair r).fst.aemeasurable,
        ((hPair r).snd.const_mul q).aemeasurable⟩
    · intro r hr
      have hh := hReal 0 q le_rfl hq r hr (by simpa using hRe0 q hq)
      calc
        _ = ∫ w, if w ∈ alive r then Real.exp (-(0:ℝ)*(H (r,w)).1-(q:ℝ)*(H (r,w)).2) else 0 ∂P := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun w => by by_cases hw : w ∈ alive r <;> simp [hw])
        _ = _ := by simpa only [Complex.ofReal_zero,Complex.ofReal_one] using hh
    · intro r hr
      have hh := hReal 1 q zero_le_one hq r hr (by simpa using hRe1 q hq)
      calc
        _ = ∫ w, if w ∈ alive r then Real.exp (-(1:ℝ)*(H (r,w)).1-(q:ℝ)*(H (r,w)).2) else 0 ∂P := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun w => by by_cases hw : w ∈ alive r <;> simp [hw])
        _ = _ := by simpa only [Complex.ofReal_zero,Complex.ofReal_one] using hh
    · intro r hr
      have hh := hReal 1 0 zero_le_one le_rfl r hr (by simpa using hRe1 0 le_rfl)
      calc
        _ = ∫ w, if w ∈ alive r then Real.exp (-(1:ℝ)*(H (r,w)).1-(0:ℝ)*(H (r,w)).2) else 0 ∂P := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun w => by by_cases hw : w ∈ alive r <;> simp [hw])
        _ = _ := by simpa only [Complex.ofReal_zero,Complex.ofReal_one] using hh
  have hSlope : Tendsto (fun q : ℝ => (κ 0 (q:ℂ)).re/q) atTop (𝓝 d) := by
    apply (killedLaplaceExponentSlopeLimitV1 η d ν Φ htr).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hΦ q hq]
  have hExtra : Tendsto (fun q : ℝ => (κ 1 0).re/q) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (κ 1 0).re)
  have hUpper : Tendsto (fun q : ℝ => (κ 0 (q:ℂ)).re/q + (κ 1 0).re/q) atTop (𝓝 d) := by
    simpa using hSlope.add hExtra
  have hSlope1 : Tendsto (fun q : ℝ => (κ 1 (q:ℂ)).re/q) atTop (𝓝 d) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hSlope hUpper
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact div_le_div_of_nonneg_right (hBounds q hq.le).1 hq.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hBounds q hq.le).2 hq.le
  have hNorm : Tendsto (fun q : ℝ => Real.exp (J q)/q) atTop (𝓝 (d/c)) := by
    apply (hSlope1.div_const c).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [hFr q hq.le,Complex.ofReal_re]
    field_simp
  have hIff : (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) := by
    constructor
    · intro h
      obtain ⟨d₀,hd₀,hlim⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift
        P X F L κ hX hNC hL hκ' 1 zero_lt_one h
      simpa only [tendsto_nhds_unique hlim hSlope] using hd₀
    · intro h
      exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping
        P X F L κ hX hNC hL hκ' 1 zero_lt_one ⟨d,h,hSlope⟩
  refine ⟨d/c,div_nonneg htr.2.1 hc.le,?_,hNorm,?_⟩
  · exact fun q hq => Kyprianou.Ch07.realLevyUnitDiscountPositiveLaplaceTestIntegrableV1 P X ψ hX hψ q hq
  · rw [hIff]
    exact (div_pos_iff_of_pos_right hc).symm

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    let g := (fun q t : ℝ => ∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P)
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * g q t / t) (Ioi 0)) ∧
      Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t) / q) atTop (𝓝 d) ∧
      ((0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) ↔ 0 < d) := by
  classical
  dsimp only
  let Psi (θ : ℝ) : ℂ := -(Complex.I * ((b * θ : ℝ) : ℂ) -
      (((sigma2 : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) +
      ∫ x : ℝ, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ * X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
    simpa only [Psi, neg_mul_neg] using hTriplet.2.2.2 t θ
  let Q := P.completion
  let Ωc := NullMeasurableSpace Omega P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  have hψQ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
      Complex.exp (-((t:ℝ):ℂ)*Psi θ) :=
    (bochnerIntegralPreservedByCompletionV1 P
      (fun w => Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)))).trans (hψ t θ)
  have hTc : IsLevyKhintchineTriplet Q Xc b sigma2 Pi := by
    refine ⟨hTriplet.1,hTriplet.2.1,hTriplet.2.2.1,?_⟩
    intro t θ
    exact (bochnerIntegralPreservedByCompletionV1 P _).trans (hTriplet.2.2.2 t θ)
  have hUB : ¬ (sigma2 = 0 ∧
      (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤) :=
    fun h => hUnboundedVariation h.2
  have hNCQ : ¬ IsCompoundPoissonProcess Q Xc := by
    intro hCP
    have hAtom := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNonCompound 0
    obtain ⟨r,hr⟩ : ∃ r : NNReal, ∀ t : NNReal,
        ENNReal.ofReal (Real.exp (-((r:ℝ)*(t:ℝ)))) ≤ Q {w | Xc t w = 0} := by
      rcases hCP with h | ⟨r,N,Y,hr,hN,hY,hPo,hRep,_⟩
      · refine ⟨0,?_⟩
        intro t
        have hh : Q {w | Xc t w = 0} = 1 := by
          rw [← measure_univ (μ := Q)]
          apply measure_congr
          filter_upwards [h] with w hw
          change (Xc t w = 0) = (w ∈ (univ : Set Ωc))
          simp [hw t]
        simp [hh]
      · refine ⟨r,?_⟩
        intro t
        have h0 := hPo t 0
        have hsub : {w | N t w = 0} ≤ᵐ[Q] {w | Xc t w = 0} := by
          filter_upwards [hRep] with w hw hw0
          change N t w = 0 at hw0
          change Xc t w = 0
          rw [hw t,hw0,Finset.range_zero,Finset.sum_empty]
        have hm := measure_mono_ae hsub
        rw [h0,poissonMeasure_singleton] at hm
        simpa [NNReal.coe_mul] using hm
    have hf : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), False := by
      filter_upwards [hAtom] with t ht
      have hh := hr t.toNNReal
      change ENNReal.ofReal (Real.exp (-((r:ℝ)*(t.toNNReal:ℝ)))) ≤ P {w | X t.toNNReal w = 0} at hh
      rw [ht] at hh
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) hh
    have hm := (ae_iff.mp hf)
    simp [Measure.restrict_apply] at hm
  obtain ⟨hU,hD,_⟩ := realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1 Q Xc b sigma2 Pi hXc hNCQ hTc hUB
  obtain ⟨d,hd,hInt,hSlope,hIff⟩ := completeSpaceFrullaniCreepingSlopeV1 Q Xc Psi hXc hNCQ hU hD hψQ
  have hEq (q t : ℝ) :
      (∫ w : Ωc, (if 0 < Xc t.toNNReal w then 1-Real.exp (-q*Xc t.toNNReal w) else 0) ∂Q) =
      (∫ w, (if 0 < X t.toNNReal w then 1-Real.exp (-q*X t.toNNReal w) else 0) ∂P) :=
    bochnerIntegralPreservedByCompletionV1 P _
  refine ⟨d,hd,?_,?_,?_⟩
  · exact fun q hq => Kyprianou.Ch07.realLevyUnitDiscountPositiveLaplaceTestIntegrableV1 P X Psi hX hψ q hq
  · apply hSlope.congr
    intro q
    have hJ : (∫ t in Ioi (0:ℝ), Real.exp (-t) *
        (∫ w : Ωc, (if 0 < Xc t.toNNReal w then 1-Real.exp (-q*Xc t.toNNReal w) else 0) ∂Q) / t) =
        (∫ t in Ioi (0:ℝ), Real.exp (-t) *
        (∫ w, (if 0 < X t.toNNReal w then 1-Real.exp (-q*X t.toNNReal w) else 0) ∂P) / t) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by dsimp only; rw [hEq q t])
    exact congrArg (fun u : ℝ => Real.exp u / q) hJ
  · exact hIff
