-- Prove2me | solution 1 for Kyprianou.Ch07.actualRegularLaddersNormalizedBoundaryV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:07:59.641541+00:00
-- url     : https://prove2.me/submissions/76d13733-9337-498b-925e-f2a9af476e04

import Mathlib
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
/-- Positive rescaling preserves an admissible local time in the regular case. -/
private theorem scaleRegularLocal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hR : IsRegularFor P X 0 (Ici 0))
    (c : NNReal) (hc : 0 < c) :
    IsAdmissibleLocalTimeAtMaximum P F X (fun t w => c * L t w) := by
  classical
  let M (t : NNReal) (w : Ω) := c * L t w
  have hc0 : (c:ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hmul (a b : NNReal) : c * a - c * b = c * (a-b) := by
    exact (mul_tsub c a b).symm
  have hSupport (w : Ω) (hw : HasLocalTimeSupportAtMaximum X L w)
      (h0 : L 0 w = 0) : HasLocalTimeSupportAtMaximum X M w := by
    obtain ⟨f,hf,hfs⟩ := hw
    refine ⟨c • f,?_,?_⟩
    · intro t
      change (c:ℝ) * f t = ((c * L t w:NNReal):ℝ)
      rw [hf,NNReal.coe_mul]
    · have h0' : M 0 w = 0 := by simp [M,h0]
      simp only [h0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero] at hfs
      simp only [h0',NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero]
      rw [StieltjesFunction.measure_smul]
      have hs : (c • f.measure).support = f.measure.support := by
        ext x
        simp only [Measure.mem_support_iff,Measure.smul_apply]
        change (∃ᶠ u : Set NNReal in (𝓝 x).smallSets, 0 < (c:ENNReal)*f.measure u) ↔ _
        simp only [pos_iff_ne_zero,ne_eq,mul_eq_zero,hc0,false_or]
      rw [hs,hfs]
  have hReg : LocalTimeRegeneration P F X M := by
    intro T hT hContact A hA B hB
    let scale (p : NNReal → ℝ × ℝ × NNReal) : NNReal → ℝ × ℝ × NNReal :=
      fun u => ((p u).1,(p u).2.1,c*(p u).2.2)
    have hs : Measurable scale := by
      apply measurable_pi_lambda
      intro u
      dsimp [scale]
      fun_prop
    have hO (w : Ω) : OriginalLocalTimeTriple X M w = scale (OriginalLocalTimeTriple X L w) := by
      funext u
      simp only [OriginalLocalTimeTriple,scale,M,hmul]
    have hS (w : Ω) : ShiftedLocalTimeTriple X M T w = scale (ShiftedLocalTimeTriple X L T w) := by
      by_cases h : T w = ⊤
      · simp [ShiftedLocalTimeTriple,h,scale]
      · funext u
        simp only [ShiftedLocalTimeTriple,h,if_false,scale,M,hmul]
    have h := hL.2.2.2.2.2.1 T hT hContact A hA (scale ⁻¹' B) (hs hB)
    simpa only [Set.mem_preimage,← hO,← hS] using h
  refine ⟨hL.1,hL.2.1,?_,?_,?_,hReg,?_,?_⟩
  · intro t
    exact measurable_const.mul (hL.2.2.1 t)
  · filter_upwards [hL.2.2.2.1,hL.2.2.2.2.2.2.1 hR] with w hw hz
    refine ⟨?_,?_,hSupport w hw.2.2 hz.2⟩
    · intro t
      exact continuousWithinAt_const.mul (hw.1 t)
    · intro s t hst
      exact mul_le_mul_of_nonneg_left (hw.2.1 hst) (show (0:NNReal) ≤ c from zero_le)
  · obtain ⟨t,ht⟩ := hL.2.2.2.2.1
    exact ⟨t,by simpa [M,mul_ne_zero,hc.ne'] using ht⟩
  · intro _
    filter_upwards [hL.2.2.2.2.2.2.1 hR] with w hw
    exact ⟨continuous_const.mul hw.1,by simp [hw.2]⟩
  · intro hi
    unfold IsRegularFor at hR
    unfold IsIrregularFor at hi
    rw [hR] at hi
    exact (one_ne_zero hi).elim

/-- On a complete space with two regular sides, actual admissible local
times can be chosen so that the Wiener-Hopf boundary is exactly normalised. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (F : NNReal → MeasurableSpace Ω) (L D : NNReal → Ω → NNReal)
      (ku kd : ℂ → ℂ → ℂ),
      IsAdmissibleLocalTimeAtMaximum P F X L ∧
      IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) D ∧
      (∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A) ∧
      (∀ t : NNReal, Measurable[F t] (X t)) ∧
      (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
        (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
        P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
          P B * P {w | ∀ i, X (times i) w ∈ A i}) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z)) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime D r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*kd a z)) ∧
      ContinuousOn (fun p : ℂ × ℂ => ku p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      ContinuousOn (fun p : ℂ × ℂ => kd p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (ku a) {z | 0 < z.re}) ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {z | 0 < z.re}) ∧
      (∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = ψ θ) := by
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
  obtain ⟨c,e,hc,he,_,_,_,hWHprod⟩ := hWH.2.2.2.2.2.2.2
  let k : NNReal := (c*e).toNNReal
  have hk : 0 < k := Real.toNNReal_pos.mpr (mul_pos hc he)
  have hkR : (k:ℝ) = c*e := Real.coe_toNNReal _ (mul_pos hc he).le
  let M (t : NNReal) (w : Ω) := k*L t w
  have hM : IsAdmissibleLocalTimeAtMaximum P F X M :=
    scaleRegularLocal P F X L hL hU k hk
  let j (a b : ℂ) := κ a b / ((k:ℝ):ℂ)
  obtain ⟨hJ,hJC,hJH⟩ :=
    actualLadderExponentTransportUnderClockScaleV1 P X L M k hk
      (Eventually.of_forall (fun w t => rfl)) κ hκ' hCont (fun a ha => hDiff a ha.le)
  have hJH' (a : ℂ) (ha : 0 ≤ a.re) :
      DifferentiableOn ℂ (j a) {z | 0 < z.re} := (hDiff a ha).div_const _
  refine ⟨F,M,D,j,K,hM,hD',hC,hA,hI,?_,?_,hJC,hCont',hJH',hDiff',?_⟩
  · intro a z ha hz r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hJ a z ha hz r
  · intro a z ha hz r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK' a z ha hz r
  · intro θ
    dsimp [j]
    rw [div_mul_eq_mul_div,← hWHprod θ,hkR]
    have hn : ((c*e:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos hc he).ne'
    field_simp [hn]
