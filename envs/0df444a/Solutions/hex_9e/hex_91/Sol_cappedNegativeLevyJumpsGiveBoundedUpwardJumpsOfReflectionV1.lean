-- Prove2me | solution 1 for cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:00:05.323656+00:00
-- url     : https://prove2.me/submissions/0a5741c7-4d7d-4c61-b849-e5289cff77c3

import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_2a.hex_1d.Thm_AvramDividend_Classical_avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Mathlib.MeasureTheory.Constructions.Pi

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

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

private theorem physicalPoissonCountAllMeansV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ w, N.N w B ∂P) = referenceIntensity ν B := by
  let c := referenceIntensity ν B
  by_cases hc : c = ⊤
  · rw [show referenceIntensity ν B = ⊤ from hc]
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ _w : Ω, (⊤ : ENNReal) ∂P :=
        lintegral_congr_ae (N.infinite_at_infinite_intensity hB hc)
      _ = ⊤ := by simp
  · let k : NNReal := c.toNNReal
    have hm := N.poisson_law hB hc
    have hPo (r : NNReal) :
        (∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure r) = (r : ENNReal) := by
      have he := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (ProbabilityTheory.integrable_id_poissonMeasure r) (Filter.Eventually.of_forall fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)
      rw [ProbabilityTheory.integral_id_poissonMeasure] at he
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using he.symm
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ p : ENNReal, p ∂P.map (fun w => N.N w B) :=
        (lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id) (N.measurable_eval hB)).symm
      _ = ∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure k := by
        rw [hm]
        change (∫⁻ p : ENNReal, p ∂(Measure.map (fun n : ℕ => (n : ENNReal))
          (ProbabilityTheory.poissonMeasure k))) = _
        exact lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id)
          (measurable_of_countable _)
      _ = (k : ENNReal) := hPo k
      _ = referenceIntensity ν B := ENNReal.coe_toNNReal hc


theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTrip : IsLevyKhintchineTriplet P X b sigma2 nu)
    (K : ℝ) (hCap : nu (Iio (-K)) = 0) :
    ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → ∀ l : ℝ,
      Tendsto (fun r => -X r w) (nhdsWithin t (Iio t)) (𝓝 l) → -X t w ≤ l+4*(max 1 K) := by
  classical
  let C := max (1:ℝ) K
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  letI : SigmaFinite nu := sigmaFiniteOfLevySquareIntegrabilityV1 nu hTrip.1 hTrip.2.1
  have hn : nu (Iio (-C)) = 0 :=
    measure_mono_null (Iio_subset_Iio (neg_le_neg (le_max_right 1 K))) hCap
  let L (t : NNReal) (w : Omega) := Function.leftLim (fun r => X r w) t
  let W (n : ℕ) : Set (ℝ × ℝ) := Ioc 0 (n:ℝ) ×ˢ Iio (-C)
  have hW (n : ℕ) : MeasurableSet (W n) := measurableSet_Ioc.prod measurableSet_Iio
  have hU (n : ℕ) : referenceIntensity nu (W n) = 0 := by
    dsimp only [W]
    rw [referenceIntensity, Measure.prod_prod, hn, mul_zero]
  have hZero (n : ℕ) : ∀ᵐ w ∂P, pathJumpMeasure X L w (W n) = 0 := by
    let A (w : Omega) (_ : Unit) : ENNReal := pathJumpMeasure X L w (W n)
    obtain ⟨G,m,Q,hQ,N,hLaw⟩ :=
      originalLevyCountProfileOnBoundedWindowV1 (I := Unit) P X b sigma2 nu hX hTrip (n:NNReal)
    letI : MeasurableSpace G := m
    letI : IsProbabilityMeasure Q := hQ
    let B (z : G) (_ : Unit) : ENNReal := N.N z (W n)
    have hM : Measurable B := measurable_pi_lambda _ (fun _ => N.measurable_eval (hW n))
    have hEq : P.map A = Q.map B := by
      simpa [A,B,L,W] using
        hLaw (Iio (-C)) measurableSet_Iio
          ⟨C,hc,fun z hz => by
            have hz' : z < -C := hz
            change C < |z|
            rw [abs_of_neg (by linarith : z < 0)]
            linarith⟩
          (fun _ => W n) (fun _ => hW n) (fun _ => by simp [W])
    have hA : AEMeasurable A P := by
      by_contra h
      have h1 := congrArg (fun μ : Measure (Unit → ENNReal) => μ univ) hEq
      have hz0 : (0 : Measure (Unit → ENNReal)) univ = 0 := by simp
      rw [Measure.map_of_not_aemeasurable h, Measure.map_apply hM MeasurableSet.univ,
        preimage_univ, hz0] at h1
      exact zero_ne_one (h1.trans (measure_univ (μ := Q)))
    have he : Measurable (fun f : Unit → ENNReal => f ()) := measurable_pi_apply ()
    have hs : (∫⁻ w, A w () ∂P) = 0 := by
      calc
        _ = ∫⁻ f : Unit → ENNReal, f () ∂(P.map A) :=
          (lintegral_map' he.aemeasurable hA).symm
        _ = ∫⁻ f : Unit → ENNReal, f () ∂(Q.map B) := by rw [hEq]
        _ = ∫⁻ z, N.N z (W n) ∂Q := lintegral_map he hM
        _ = _ := (physicalPoissonCountAllMeansV1 Q nu N (W n) (hW n)).trans (hU n)
    exact (lintegral_eq_zero_iff' (he.comp_aemeasurable hA)).mp hs
  have hm : ∀ᵐ w ∂P, ∀ n, pathJumpMeasure X L w (W n) = 0 := ae_all_iff.mpr hZero
  filter_upwards [hm,hX.2.2.2.2] with w hw hPath
  intro t ht l hlim
  let f (r : NNReal) (_ : Unit) := X r w
  have hf : Measurable (fun p : NNReal × Unit => f p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation f
      (fun _ => measurable_const) (fun _ s => (hPath s).1)
  have hleft (s : NNReal) (hs : 0 < s) :
      ∃ y : ℝ, Tendsto (fun u => X u w) (𝓝[<] s) (𝓝 y) :=
    ((hPath s).2.resolve_left hs.ne')
  have hml : Measurable (fun p : NNReal × Unit => Function.leftLim (fun r => f r p.2) p.1) :=
    AvramDividend.Classical.avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits
      f hf (measurable_of_countable _) (fun _ => hleft)
  have hp : Measurable (fun r : NNReal => (r, ())) := measurable_id.prodMk measurable_const
  have hmX : Measurable (fun r => X r w) := hf.comp hp
  have hmL : Measurable (fun r => L r w) := hml.comp hp
  have hTo : Tendsto Real.toNNReal (𝓝[<] (t:ℝ)) (𝓝[<] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      by_cases hr0 : 0 ≤ r
      · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hr
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr0)]
        exact ht
  letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  letI : (𝓝[<] t).NeBot := hTo.neBot
  have hOrig : Tendsto (fun r => X r w) (𝓝[<] t) (𝓝 (-l)) := by
    simpa only [neg_neg] using hlim.neg
  have hCanon : Tendsto (fun r => X r w) (𝓝[<] t) (𝓝 (L t w)) := by
    have hh := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun r => X r w) (a := t) ⟨-l,by simpa using hOrig⟩
    unfold Function.leftLimWithin at hh
    rwa [show Iio t ∩ (univ : Set NNReal) = Iio t from inter_univ _] at hh
  have hLval : L t w = -l := tendsto_nhds_unique hCanon hOrig
  by_contra! hh
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  obtain ⟨n,hn'⟩ := exists_nat_gt (t:ℝ)
  have hz : X t w - L t w < -C := by rw [hLval]; change l+4*C < -X t w at hh; linarith
  let U := {s : NNReal | 0 < s ∧ X s w ≠ L s w ∧ ((s:ℝ),X s w-L s w) ∈ W n}
  have hmem : t ∈ U := ⟨ht, by intro h; rw [h,sub_self] at hz; linarith,
    ⟨⟨ht',hn'.le⟩,hz⟩⟩
  have hzU : (U.encard : ENNReal) = 0 := by
    rw [← Kyprianou.Ch04.pathJumpMeasureCountV1 X L w hmX hmL (W n) (hW n)]
    exact hw n
  have hlo : (1:ENNReal) ≤ (U.encard : ENNReal) := by
    have hh' := Set.encard_mono (Set.singleton_subset_iff.mpr hmem)
    exact_mod_cast (by simpa using hh' : (1:ℕ∞) ≤ U.encard)
  rw [hzU] at hlo
  exact (not_le_of_gt (zero_lt_one : (0:ENNReal) < 1)) hlo
