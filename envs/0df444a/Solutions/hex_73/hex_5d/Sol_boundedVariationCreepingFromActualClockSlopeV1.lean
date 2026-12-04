-- Prove2me | solution 1 for boundedVariationCreepingFromActualClockSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:26:15.104147+00:00
-- url     : https://prove2.me/submissions/05a3e9e9-45ec-4fae-a049-2d2aae0a680f

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_a9.hex_9d.Thm_runningMaximumInheritsPositivePartOfInitialSlopeV1
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

private theorem nonnegativeClockCompositionInitialSlopeV1
    (M : NNReal → ℝ) (T : NNReal → NNReal) (d a : ℝ) (hM0 : M 0 = 0)
    (hm : Tendsto (fun t => M t/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d))
    (hs : Tendsto (fun r => (T r:ℝ)/(r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 a)) :
    Tendsto (fun r => M (T r)/(r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 (d*a)) := by
  let G (t : NNReal) : ℝ := if t = 0 then d else M t/(t:ℝ)
  have hG : Tendsto G (𝓝 (0:NNReal)) (𝓝 d) := by
    have hUnion : Ioi (0:NNReal) ∪ {0} = univ := by
      ext t
      rcases eq_or_lt_of_le (show (0:NNReal) ≤ t from bot_le) with ht | ht
      · simp [← ht]
      · simp [ht]
    rw [← nhdsWithin_univ,← hUnion,nhdsWithin_union,tendsto_sup]
    constructor
    · apply hm.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with t ht
      simp [G, (show 0<t from ht).ne']
    · rw [nhdsWithin_singleton]
      change Filter.map G (pure (0:NNReal)) ≤ 𝓝 d
      rw [Filter.map_pure,show G 0 = d by simp [G]]
      exact pure_le_nhds _
  have h0 : Tendsto (fun t : NNReal => (t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.continuousWithinAt
  have hTr : Tendsto (fun r => (T r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hh := hs.mul h0
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with r hr
    exact div_mul_cancel₀ _ (show (r:ℝ) ≠ 0 by exact_mod_cast (show 0<r from hr).ne')
  have hT : Tendsto T (𝓝[Ioi 0] 0) (𝓝 0) := NNReal.tendsto_coe.mp hTr
  have hh := (hG.comp hT).mul hs
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with r hr
  by_cases ht : T r = 0
  · simp [Function.comp_def,G,ht,hM0]
  · have hn : (T r:ℝ) ≠ 0 := by exact_mod_cast ht
    change G (T r)*((T r:ℝ)/(r:ℝ)) = M (T r)/(r:ℝ)
    simp only [G,ht,if_false]
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

private theorem initialKilledPathSlopeEqualsExponentSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : NNReal → Ω → ℝ) (A : NNReal → Ω → Prop)
    [∀ s w, Decidable (A s w)]
    (φ : ℝ → ℝ) (d e : ℝ)
    (hNonnegative : ∀ s : NNReal, ∀ᵐ w ∂P, A s w → 0 ≤ H s w)
    (hSurvive : ∀ᵐ w ∂P, ∃ δ : NNReal, 0 < δ ∧ ∀ s : NNReal, s < δ → A s w)
    (hPath : ∀ᵐ w ∂P, Tendsto (fun s : NNReal => H s w/(s:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d))
    (hLap : ∀ s : NNReal, ∀ q : ℝ, 0 ≤ q →
      (∫ w, if A s w then Real.exp (-q*H s w) else 0 ∂P) = Real.exp (-(s:ℝ)*φ q))
    (hRate : Tendsto (fun q : ℝ => φ q/q) atTop (𝓝 e))
    (r : ℕ → NNReal) (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝[Ioi 0] 0))
    (hInv : Tendsto (fun n => ((r n:NNReal):ℝ)⁻¹) atTop atTop) : d = e := by
  let q (n : ℕ) : ℝ := ((r n:NNReal):ℝ)⁻¹
  let f (n : ℕ) (w : Ω) : ℝ := if A (r n) w then Real.exp (-q n*H (r n) w) else 0
  have hq (n : ℕ) : 0 ≤ q n := by
    exact inv_nonneg.mpr (NNReal.coe_nonneg _)
  have hFormula (n : ℕ) : (∫ w, f n w ∂P) = Real.exp (-(r n:ℝ)*φ (q n)) :=
    hLap (r n) (q n) (hq n)
  have hFInt (n : ℕ) : Integrable (f n) P := by
    by_contra! hc
    have hn := hFormula n
    rw [integral_undef hc] at hn
    exact (Real.exp_ne_zero _) hn.symm
  have hB (n : ℕ) : ∀ᵐ w ∂P, ‖f n w‖ ≤ (1:ℝ) := by
    filter_upwards [hNonnegative (r n)] with w hw
    by_cases hA : A (r n) w
    · simp only [f,hA,if_true,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq n)) (hw hA))
    · simp [f,hA]
  have hCon : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (Real.exp (-d))) := by
    filter_upwards [hSurvive,hPath] with w hsur hpath
    obtain ⟨δ,hδ,hAlive⟩ := hsur
    have he : ∀ᶠ n in atTop, r n < δ := hr0 (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
    have hh := (Real.continuous_exp.tendsto (-d)).comp ((hpath.comp hr0).neg)
    apply hh.congr'
    filter_upwards [he] with n hn
    simp only [Function.comp_apply,f,q, hAlive (r n) hn,if_true,div_eq_mul_inv]
    congr 1
    ring
  have hdLim := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := P)
    (F := f) (f := fun _ : Ω => Real.exp (-d)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun n => (hFInt n).aestronglyMeasurable) (Eventually.of_forall hB)
    (integrable_const _) hCon
  have hMain : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (Real.exp (-d))) := by
    simpa using hdLim
  have heLim : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (Real.exp (-e))) := by
    have he := (Real.continuous_exp.tendsto (-e)).comp ((hRate.comp hInv).neg)
    apply he.congr
    intro n
    rw [hFormula]
    change Real.exp (-(φ (q n) / q n)) = _
    congr 1
    simp only [q,div_inv_eq_mul]
    ring
  have hf : -d = -e := Real.exp_injective (tendsto_nhds_unique hMain heLim)
  linarith

private theorem positiveInitialPathSlopeForcesLowerIrregularityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (d : ℝ) (hd : 0 < d)
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d)) :
    IsIrregularFor P X 0 (Iio 0) := by
  unfold IsIrregularFor
  rw [← measure_empty (μ := P)]
  apply measure_congr
  filter_upwards [hSlope] with w hw
  apply propext
  change firstEntranceTime X 0 (Iio 0) w = 0 ↔ False
  constructor
  · intro hh
    have he := hw (eventually_gt_nhds hd)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    let δ : NNReal := ε.toNNReal
    have hδ : 0 < δ := Real.toNNReal_pos.mpr hε
    have hlow : (δ : WithTop NNReal) ≤ firstEntranceTime X 0 (Iio 0) w := by
      apply le_sInf
      rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! htδ
      have hdist : dist t 0 < ε := by
        rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        have h' : (t:ℝ) < δ := by exact_mod_cast htδ
        simpa [δ,Real.coe_toNNReal _ hε.le] using h'
      have hPos : 0 < X t w := by
        have htR : 0 < (t:ℝ) := by exact_mod_cast ht
        have hRatio : 0 < X t w / (t:ℝ) := hsub ⟨hdist,ht⟩
        exact (div_pos_iff.mp hRatio).elim And.left (fun e => (not_lt_of_gt htR e.2).elim)
      exact (not_lt_of_ge hPos.le) (by simpa using hx)
    rw [hh] at hlow
    exact (not_le_of_gt hδ) (WithTop.coe_le_coe.mp hlow)
  · exact False.elim
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (δ : ℝ) (a : NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b))
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 δ))
    (hOcc : ∀ᵐ w ∂P, ∀ t : NNReal,
      (∫ s in Icc (0:NNReal) t, if X s w = runningMaximum X s w then (1:ℝ) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) = (a:ℝ)*(L t w:ℝ)) :
    (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      0 < max δ 0 * (a:ℝ)) := by
  classical
  obtain ⟨η,d,ν,Φ,hTrip,hΦ⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P X F L κ hX hL hComplete hAdapted hIndependent hκ
  obtain ⟨_,_,hT⟩ := Kyprianou.Ch06.ascendingLadderTimeDriftV2 P F X L a hX hL
    hComplete hAdapted hIndependent hOcc
  let H (s : NNReal) (w : Ω) : ℝ := runningMaximum X ((inverseLocalTime L s w).untopD 0) w
  let A (s : NNReal) (w : Ω) := inverseLocalTime L s w ≠ ⊤
  have hInitial : ∀ᵐ w ∂P, ∃ ε : NNReal, 0 < ε ∧ ∀ s : NNReal, s < ε → A s w :=
    hT.mono fun w hw => hw.1
  have hNonneg (r : NNReal) : ∀ᵐ w ∂P, A r w → 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hp _
    let t := (inverseLocalTime L r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hp u).1) (fun u => by
        rcases (hp u).2 with hu | hLim
        · subst u
          exact ⟨X 0 w, by simp⟩
        · exact hLim) t
    have hB : BddAbove ((fun u => X u w) '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hB ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hPath : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => H t w/(t:ℝ)) (𝓝[Ioi 0] 0)
      (𝓝 (max δ 0 * (a:ℝ))) := by
    filter_upwards [hT,hSlope,hX.2.1] with w htw hsw h0
    have hM := runningMaximumInheritsPositivePartOfInitialSlopeV1 X w δ h0 hsw
    have hZero : runningMaximum X 0 w = 0 := by
      unfold runningMaximum
      simp [h0]
    have hi : Tendsto (fun r : NNReal => (((inverseLocalTime L r w).untopD 0 / r : NNReal):ℝ))
        (𝓝[Ioi 0] 0) (𝓝 (a:ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp htw.2
    exact nonnegativeClockCompositionInitialSlopeV1 (fun t => runningMaximum X t w)
      (fun u => (inverseLocalTime L u w).untopD 0) (max δ 0) a hZero hM
      (by simpa only [NNReal.coe_div] using hi)
  have hLap (s : NNReal) (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, if A s w then Real.exp (-q*H s w) else 0 ∂P) = Real.exp (-(s:ℝ)*Φ q) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    have hs := (h q hq).2 s
    have he : (κ 0 (q:ℂ)).re = Φ q := by rw [hΦ q hq]; simp
    rw [he] at hs
    simpa [A,H,not_not] using hs
  have hRate := Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1 η d ν Φ hTrip
  let r (n : ℕ) : NNReal := (1/2)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0r : Tendsto (fun n => (r n:ℝ)) atTop (𝓝 0) := by
    simpa [r,NNReal.coe_div,NNReal.coe_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  have hr0 : Tendsto r atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hr0r,Eventually.of_forall hr⟩
  have hInv : Tendsto (fun n => (r n:ℝ)⁻¹) atTop atTop := by
    simpa [r,NNReal.coe_div,NNReal.coe_pow,inv_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have he := initialKilledPathSlopeEqualsExponentSlopeV1 P H A Φ (max δ 0 * (a:ℝ)) d
    hNonneg hInitial hPath hLap hRate r hr hr0 hInv
  have hKrate : Tendsto (fun q : ℝ => (κ 0 (q:ℂ)).re/q) atTop (𝓝 d) := by
    apply hRate.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hΦ q hq]
  rw [he]
  constructor
  · intro h
    obtain ⟨d',hd',h'⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift P X F L κ hX hNC hL hκ 1 zero_lt_one h
    simpa only [tendsto_nhds_unique h' hKrate] using hd'
  · intro h
    exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping P X F L κ hX hNC hL hκ 1 zero_lt_one ⟨d,h,hKrate⟩
