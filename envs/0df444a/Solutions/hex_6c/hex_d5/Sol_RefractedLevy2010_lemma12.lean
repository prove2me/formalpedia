-- Prove2me | solution 1 for RefractedLevy2010.lemma12
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:16:22.24987+00:00
-- url     : https://prove2.me/submissions/69560b30-bcd5-446b-beff-1c19a6aeab84

import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability
import Theorems.hex_d5.hex_21.Thm_RefractedLevy2010_Bridges_uniformCauchyRealLimit
import Mathlib.Topology.UniformSpace.UniformApproximation
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false


private theorem rateIntegrable {Ω : Type*} [MeasurableSpace Ω]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U) (b : ℝ) (ω : Ω) (a z : ℝ) :
    IntervalIntegrable (fun s : ℝ => if b < U s.toNNReal ω then (1 : ℝ) else 0)
      volume a z := by
  have hm : Measurable (fun s : ℝ => U s.toNNReal ω) :=
    hU.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hi : Measurable (fun s : ℝ => if b < U s.toNNReal ω then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt measurable_const hm) measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    hi.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  by_cases h : b < U s.toNNReal ω <;> simp [h]

private theorem localCauchy {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ → ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (hreg : ∀ n, Regular (Un n))
    (heq : ∀ n (t : ℝ≥0), Un n t ω = x + A n t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < Un n s.toNNReal ω then (1 : ℝ) else 0)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (hA : ∀ m ≥ N, ∀ n ≥ N, ∀ t ≤ T, |A m t ω - A n t ω| ≤ ε) :
    ∀ m ≥ N, ∀ n ≥ N, ∀ t ≤ T, |Un m t ω - Un n t ω| ≤ 2*ε := by
  intro m hm n hn t ht
  let rate : ℝ → ℝ := fun y => if b < y then 1 else 0
  have hmono : Monotone rate := by
    intro y z hyz
    by_cases hy : b < y
    · simp [rate, hy, hy.trans_le hyz]
    · by_cases hz : b < z <;> simp [rate, hy, hz]
  convert (RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
    (fun s => x + A m s.toNNReal ω) (fun s => x + A n s.toNNReal ω)
    (fun s => Un m s.toNNReal ω) (fun s => Un n s.toNNReal ω)
    rate hmono δ T ε hδ T.coe_nonneg hε.le
    (rateIntegrable _ (hreg m) b ω) (rateIntegrable _ (hreg n) b ω) ?_ ?_ ?_
    (t : ℝ) ⟨t.coe_nonneg, ht⟩) using 1
  all_goals try simp only [Real.toNNReal_coe]
  · intro s hs
    simpa [rate, Real.coe_toNNReal s hs.1] using heq m s.toNNReal
  · intro s hs
    simpa [rate, Real.coe_toNNReal s hs.1] using heq n s.toNNReal
  · intro s hs
    rw [add_sub_add_left_eq_sub]
    exact hA m hm n hn s.toNNReal
      (by exact_mod_cast (show (s.toNNReal : ℝ) ≤ (T : ℝ) by simpa [Real.coe_toNNReal s hs.1] using hs.2))
set_option maxHeartbeats 800000 in
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n)) :
    ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧ UniformOnCompacts P Un U := by
  classical
  let G : Set Ω := {ω | (∀ n (t : ℝ≥0), Un n t ω = x + (Xn n).X t ω - δ *
       ∫ s in (0 : ℝ)..(t : ℝ), if b < Un n s.toNNReal ω then (1 : ℝ) else 0) ∧
    (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0), |(Xn n).X t ω - X.X t ω| < ε)}
  have hae : ∀ᵐ ω ∂P, ω ∈ G :=
    (ae_all_iff.mpr (fun n => (hUn n).2.2)).and
      (ae_all_iff.mpr (fun k : ℕ => happrox.2.1 (k : ℝ≥0)))
  have hmeas : MeasurableSet G :=
    by
      have hz : P Gᶜ = 0 := by
        change P {a | a ∉ G} = 0
        exact ae_iff.mp hae
      have hm : MeasurableSet Gᶜ := (𝓕.le 0) _ (hcomplete Gᶜ hz)
      exact MeasurableSet.of_compl hm
  have hC (ω : Ω) (hω : ω ∈ G) (T : ℝ≥0) :
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Iic T,
        |Un m t ω - Un n t ω| < ε := by
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge T
    obtain ⟨N,hN⟩ := hω.2 k (ε/8) (by positivity)
    have hA : ∀ m ≥ N, ∀ n ≥ N, ∀ t ≤ T,
        |(Xn m).X t ω - (Xn n).X t ω| ≤ ε/4 := by
      intro m hm n hn t ht
      calc
        _ ≤ |(Xn m).X t ω - X.X t ω| + |(Xn n).X t ω - X.X t ω| := by
          rw [abs_sub_comm ((Xn n).X t ω) (X.X t ω)]
          exact abs_sub_le _ _ _
        _ ≤ _ := by linarith [hN m hm t (ht.trans hk), hN n hn t (ht.trans hk)]
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    have hb := localCauchy (fun m => (Xn m).X) Un ω δ b x hδ.1.le
      (fun n => (hUn n).2.1) hω.1 T (ε/4) (by positivity) N hA m hm n hn t ht
    linarith
  have H (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      ∃ l : ℝ, Tendsto (fun n => Un n t ω) atTop (𝓝 l) := by
    obtain ⟨f,hf,_⟩ := RefractedLevy2010.Bridges.uniformCauchyRealLimit
      (fun n t => Un n t ω) (Iic t) (hC ω hω t)
    exact ⟨f t,hf t (mem_Iic.mpr le_rfl)⟩
  let U : ℝ≥0 → Ω → ℝ := fun t ω => if hω : ω ∈ G then (H ω hω t).choose else 0
  have hU (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      Tendsto (fun n => Un n t ω) atTop (𝓝 (U t ω)) := by
    simpa only [U, dif_pos hω] using (H ω hω t).choose_spec
  have hUniform (ω : Ω) (hω : ω ∈ G) (T : ℝ≥0) :
      TendstoUniformlyOn (fun n t => Un n t ω) (fun t => U t ω) atTop (Iic T) := by
    obtain ⟨f,hf,hl⟩ := RefractedLevy2010.Bridges.uniformCauchyRealLimit
      (fun n t => Un n t ω) (Iic T) (hC ω hω T)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hl ε hε
    exact eventually_atTop.mpr ⟨N, fun n hn t ht => by
      rw [show U t ω = f t from tendsto_nhds_unique (hU ω hω t) (hf t ht)]
      simpa only [Real.dist_eq, abs_sub_comm] using hN n hn t ht⟩
  have hUm : Measurable (Function.uncurry U) := by
    let F : ℕ → (ℝ≥0 × Ω) → ℝ := fun n z => if z.2 ∈ G then Un n z.1 z.2 else 0
    have hF : ∀ n, Measurable (F n) := fun n =>
      ((hUn n).2.1.1).ite (hmeas.preimage measurable_snd) measurable_const
    refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr fun z => ?_)
    by_cases hz : z.2 ∈ G
    · simpa [F, Function.uncurry, U, hz] using hU z.2 hz z.1
    · simpa [F, Function.uncurry, U, hz] using
         (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hcont (ω : Ω) (hω : ω ∈ G) : Continuous (fun t => U t ω - X.X t ω) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let f : ℕ → ℝ≥0 → ℝ := fun n s => Un n s ω - (Xn n).X s ω
    have hf (n : ℕ) : Continuous (f n) := by
      have hI := rateIntegrable (Un n) (hUn n).2.1 b ω
      have he : f n = fun s : ℝ≥0 => x - δ *
          ∫ r in (0 : ℝ)..(s : ℝ), if b < Un n r.toNNReal ω then (1 : ℝ) else 0 := by
        funext s
        dsimp [f]
        rw [hω.1 n s]
        ring
      rw [he]
      exact continuous_const.sub (continuous_const.mul
        ((intervalIntegral.continuous_primitive hI 0).comp continuous_subtype_val))
    obtain ⟨k,hk⟩ := exists_nat_gt t
    have hX : TendstoUniformlyOn (fun n s => (Xn n).X s ω) (fun s => X.X s ω) atTop
        (Iic (k : ℝ≥0)) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε => by
      obtain ⟨N,hN⟩ := hω.2 k ε hε
      exact eventually_atTop.mpr ⟨N, fun n hn s hs => by
        simpa only [Real.dist_eq, abs_sub_comm] using hN n hn s hs⟩
    have hu := (hUniform ω hω (k : ℝ≥0)).sub hX
    have hw := hu.continuousOn (Frequently.of_forall fun n => (hf n).continuousOn)
    exact (hw t hk.le).continuousAt (Iic_mem_nhds hk)
  refine ⟨U, ⟨hUm, ?_, ?_⟩, ?_⟩
  · intro ω t
    by_cases hω : ω ∈ G
    · have hc := (hcont ω hω).continuousAt.continuousWithinAt.add (X.rightCont ω t)
      change ContinuousWithinAt (fun s => U s ω - X.X s ω + X.X s ω) (Ici t) t at hc
      simpa only [sub_add_cancel] using hc
    · simpa [U, hω] using
        (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : ℝ)) (Ici t) t)
  · intro ω t ht
    by_cases hω : ω ∈ G
    · obtain ⟨l,hl⟩ := X.leftLim ω t ht
      refine ⟨U t ω - X.X t ω + l, ?_⟩
      simpa only [sub_add_cancel] using
        (((hcont ω hω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add hl)
    · exact ⟨0, by simpa [U, hω] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] t) (𝓝 0))⟩
  · intro T
    filter_upwards [hae] with ω hω
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hUniform ω hω T) ε hε)
    refine ⟨N, fun n hn t ht => ?_⟩
    have hh := hN n hn t (mem_Iic.mpr ht)
    rw [Real.dist_eq, abs_sub_comm] at hh
    exact hh
