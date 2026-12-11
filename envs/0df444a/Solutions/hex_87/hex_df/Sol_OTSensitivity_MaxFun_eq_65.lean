-- Prove2me | solution 1 for OTSensitivity.MaxFun.eq_65
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:47:17.09755+00:00
-- url     : https://prove2.me/submissions/e76765c8-0743-4598-b5e7-feabaa62e386

import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting

open MeasureTheory ProbabilityTheory Filter Set Metric Topology TopologicalSpace
open scoped ENNReal NNReal

namespace OTSensitivity.MaxFun

private theorem half_add_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1

private theorem isProbabilityMeasure_halfMix {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) := by
  constructor
  simpa using half_add_half

private noncomputable def twoPoint {Y : Type*} [MeasurableSpace Y] (p : Y × Y) : Measure Y :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac p.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac p.2

private instance {Y : Type*} [MeasurableSpace Y] (p : Y × Y) :
    IsProbabilityMeasure (twoPoint p) := isProbabilityMeasure_halfMix _ _

/-- Tightness of the marginal families gives a weak limit with the same cost bound. -/
private theorem cost_le_of_weak_limit {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (k : Y → Y → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (ν ρ : ProbabilityMeasure Y) (ρn : ℕ → ProbabilityMeasure Y)
    (hρ : Tendsto ρn atTop (𝓝 ρ))
    (πn : ℕ → ProbabilityMeasure (Y × Y))
    (hfst : ∀ n, (πn n : Measure (Y × Y)).map Prod.fst = (ν : Measure Y))
    (hsnd : ∀ n, (πn n : Measure (Y × Y)).map Prod.snd = (ρn n : Measure Y))
    (C : ℝ≥0∞) (hC : ∀ n, ∫⁻ z, k z.1 z.2 ∂(πn n : Measure (Y × Y)) ≤ C) :
    RWPI.SqrtLasso.transportCost k (ν : Measure Y) (ρ : Measure Y) ≤ C := by
  classical
  have hTν : IsTightMeasureSet ({(ν : Measure Y)} : Set (Measure Y)) :=
    isTightMeasureSet_singleton
  let S := insert ρ (range ρn)
  have hTρ : IsTightMeasureSet {μ | ∃ ρ' ∈ S, (ρ' : Measure Y) = μ} :=
    isTightMeasureSet_of_isCompact_closure hρ.isCompact_insert_range.closure
  have hTπ : IsTightMeasureSet {μ | ∃ π ∈ range πn, (π : Measure (Y × Y)) = μ} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    have hp : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTν _ hp
    obtain ⟨L, hL, hLρ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTρ _ hp
    refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hKL : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
      ext z
      simp only [mem_compl_iff, mem_prod, mem_union, mem_preimage, not_and_or]
    calc
      (πn n : Measure (Y × Y)) (K ×ˢ L)ᶜ ≤
          (ν : Measure Y) Kᶜ + (ρn n : Measure Y) Lᶜ := by
        rw [← hfst n, ← hsnd n, Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
          Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl, hKL]
        exact measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hKν _ (mem_singleton _))
        (hLρ _ ⟨ρn n, mem_insert_of_mem _ (mem_range_self n), rfl⟩)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨π, _, a, ha, hπ⟩ :=
    (isCompact_closure_of_isTightMeasureSet hTπ).isSeqCompact
      (x := πn) (fun n => subset_closure (mem_range_self n))
  have hfπ : π.map measurable_fst.aemeasurable = ν := by
    apply tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hπ)
    have eq (n : ℕ) : (πn (a n)).map measurable_fst.aemeasurable = ν :=
      ProbabilityMeasure.toMeasure_injective (hfst _)
    simpa only [Function.comp_def, eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ν) atTop (𝓝 ν))
  have hsπ : π.map measurable_snd.aemeasurable = ρ := by
    apply tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hπ)
    have eq (n : ℕ) : (πn (a n)).map measurable_snd.aemeasurable = ρn (a n) :=
      ProbabilityMeasure.toMeasure_injective (hsnd _)
    simpa only [Function.comp_def, eq] using hρ.comp ha.tendsto_atTop
  have htruncate (m : ℕ) : ∫⁻ z, min (k z.1 z.2) (m : ℝ≥0∞) ∂(π : Measure (Y × Y)) ≤ C := by
    let f (z : Y × Y) := min (k z.1 z.2) (m : ℝ≥0∞)
    have hf : Continuous f := hk.min continuous_const
    have hfin (z : Y × Y) : f z ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)
    let g : C(Y × Y, ℝ≥0) := ⟨fun z => (f z).toNNReal,
      ENNReal.continuousOn_toNNReal.comp_continuous hf hfin⟩
    let G : BoundedContinuousFunction (Y × Y) ℝ≥0 := BoundedContinuousFunction.mkOfBound g (m : ℝ) (by
      intro x y
      have hb (z : Y × Y) : (g z : ℝ) ≤ (m : ℝ) := by
        have : (g z : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
          change (↑(f z).toNNReal : ℝ≥0∞) ≤ _
          rw [ENNReal.coe_toNNReal (hfin z)]
          exact min_le_right _ _
        exact_mod_cast this
      rw [NNReal.dist_eq, abs_le]
      constructor <;> linarith [hb x, hb y, (g x).coe_nonneg, (g y).coe_nonneg])
    have hlim := (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction G).continuousAt.tendsto.comp hπ
    simp only [Function.comp_def, G, BoundedContinuousFunction.mkOfBound_coe, g, ContinuousMap.coe_mk, ENNReal.coe_toNNReal (hfin _)] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (lintegral_mono fun _ => min_le_left _ _).trans (hC _))
  have hfull : ∫⁻ z, k z.1 z.2 ∂(π : Measure (Y × Y)) ≤ C := by
    have eq (z : Y × Y) : (⨆ m : ℕ, min (k z.1 z.2) (m : ℝ≥0∞)) = k z.1 z.2 := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    calc
      _ = ∫⁻ z, ⨆ m : ℕ, min (k z.1 z.2) (m : ℝ≥0∞) ∂(π : Measure (Y × Y)) :=
        lintegral_congr fun z => (eq z).symm
      _ ≤ C := by
        rw [lintegral_iSup (f := fun (m : ℕ) (z : Y × Y) => min (k z.1 z.2) (m : ℝ≥0∞))
          (fun _ => hk.measurable.min measurable_const)
          (fun _ _ h z => min_le_min_left _ (by exact_mod_cast h))]
        exact iSup_le htruncate
  exact (iInf_le_of_le (π : Measure (Y × Y))
    (iInf_le_of_le ⟨inferInstance, congrArg ProbabilityMeasure.toMeasure hfπ,
      congrArg ProbabilityMeasure.toMeasure hsπ⟩ le_rfl)).trans hfull

private theorem exists_le_iInf_add {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞)
    (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ i, f i ≤ (⨅ j, f j) + δ := by
  by_cases h : (⨅ j, f j) = ∞
  · exact ⟨Classical.arbitrary ι, by simp [h]⟩
  · obtain ⟨i, hi⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right h hδ.ne')
    exact ⟨i, hi.le⟩

/-- Choose one near-minimizing coupling per ball, then index by the first ball containing the pair. -/
private theorem approximate_couplings {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (k : Y → Y → ℝ≥0∞) (ν : Measure Y) [IsProbabilityMeasure ν]
    (r : ℝ) (hr : 0 < r) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ (g : Y × Y → Y × Y) (π : Y × Y → Measure (Y × Y)),
      Measurable g ∧ Measurable π ∧ (∀ p, dist (g p) p ≤ 2 * r) ∧
      ∀ p, IsProbabilityMeasure (π p) ∧ (π p).map Prod.fst = ν ∧
        (π p).map Prod.snd = twoPoint (g p) ∧
        (∫⁻ z, k z.1 z.2 ∂π p) ≤ RWPI.SqrtLasso.transportCost k ν (twoPoint p) + δ := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq (Y × Y)
  have hcover (p : Y × Y) : ∃ j, p ∈ ball (d j) r := hd.exists_dist_lt p hr
  let j (p : Y × Y) := Nat.find (hcover p)
  have hj : Measurable j := measurable_find hcover fun _ => measurableSet_ball
  let Q (i : ℕ) := {q : (Y × Y) × Measure (Y × Y) // q.1 ∈ ball (d i) r ∧
    IsProbabilityMeasure q.2 ∧ q.2.map Prod.fst = ν ∧ q.2.map Prod.snd = twoPoint q.1}
  have hQ (i : ℕ) : Nonempty (Q i) :=
    ⟨⟨(d i, ν.prod (twoPoint (d i))), mem_ball_self hr, inferInstance,
      by simp, by simp⟩⟩
  let F (i : ℕ) (q : Q i) := ∫⁻ z, k z.1 z.2 ∂q.val.2
  choose q hq using fun i => @exists_le_iInf_add (Q i) (hQ i) (F i) δ hδ
  refine ⟨fun p => (q (j p)).val.1, fun p => (q (j p)).val.2,
    (measurable_from_nat (f := fun i => (q i).val.1)).comp hj,
    (measurable_from_nat (f := fun i => (q i).val.2)).comp hj, ?_, ?_⟩
  · intro p
    have hqball := (q (j p)).property.1
    have hpball : p ∈ ball (d (j p)) r := Nat.find_spec (hcover p)
    exact (dist_triangle_right _ _ (d (j p))).trans (by linarith [mem_ball.mp hqball, mem_ball.mp hpball])
  · intro p
    obtain ⟨_, hp, hfst, hsnd⟩ := (q (j p)).property
    refine ⟨hp, hfst, hsnd, (hq (j p)).trans (add_le_add_left ?_ _)⟩
    refine le_iInf fun π => le_iInf fun hπ => ?_
    exact iInf_le (F (j p)) ⟨(p, π), Nat.find_spec (hcover p), hπ⟩

private theorem lintegral_halfMix {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ : Measure Y) (f : Y → ℝ≥0∞) :
    (∫⁻ y, f y ∂((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂)) =
      (1 / 2 : ℝ≥0∞) * (∫⁻ y, f y ∂μ₁) + (1 / 2 : ℝ≥0∞) * (∫⁻ y, f y ∂μ₂) := by
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

private theorem lintegral_twoPoint {Y : Type*} [MeasurableSpace Y]
    (p : Y × Y) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂twoPoint p) = (1 / 2 : ℝ≥0∞) * f p.1 + (1 / 2 : ℝ≥0∞) * f p.2 := by
  simp only [twoPoint, lintegral_halfMix, lintegral_dirac' _ hf]

/-- Bounded continuous tests identify the limit of the averaged two-point marginals. -/
private theorem tendsto_averaged_marginals {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y]
    [BorelSpace Y] (ν₁ ν₂ : Measure Y) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (g : ℕ → Y × Y → Y × Y) (hg : ∀ n, Measurable (g n))
    (hlim : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 p))
    (ρ : ProbabilityMeasure Y)
    (hρ : (ρ : Measure Y) = (1 / 2 : ℝ≥0∞) • ν₁ + (1 / 2 : ℝ≥0∞) • ν₂)
    (π : ℕ → ProbabilityMeasure (Y × Y))
    (κ : ℕ → Y × Y → Measure (Y × Y)) (hκ : ∀ n, Measurable (κ n))
    (hπ : ∀ n, (π n : Measure (Y × Y)) = (ν₁.prod ν₂).bind (κ n))
    (hsnd : ∀ n p, (κ n p).map Prod.snd = twoPoint (g n p)) :
    Tendsto (fun n => (π n).map measurable_snd.aemeasurable) atTop (𝓝 ρ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  let F (p : Y × Y) := (1 / 2 : ℝ≥0∞) * (f p.1 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * (f p.2 : ℝ≥0∞)
  have hf : Measurable (fun y => (f y : ℝ≥0∞)) := f.measurable_coe_ennreal_comp
  have hF : Continuous F := by
    dsimp [F]
    have : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
    fun_prop
  have hn (n : ℕ) :
      (∫⁻ y, (f y : ℝ≥0∞) ∂((π n).map measurable_snd.aemeasurable : Measure Y)) =
        ∫⁻ p, F (g n p) ∂(ν₁.prod ν₂) := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hf measurable_snd, hπ n,
      Measure.lintegral_bind (hκ n).aemeasurable (show Measurable (fun z : Y × Y => (f z.2 : ℝ≥0∞)) from hf.comp measurable_snd).aemeasurable]
    apply lintegral_congr
    intro p
    rw [← lintegral_map hf measurable_snd, hsnd n p, lintegral_twoPoint _ hf]
  have htarget : (∫⁻ y, (f y : ℝ≥0∞) ∂(ρ : Measure Y)) = ∫⁻ p, F p ∂(ν₁.prod ν₂) := by
    have hf₁ : Measurable (fun z : Y × Y => (f z.1 : ℝ≥0∞)) := hf.comp measurable_fst
    have hf₂ : Measurable (fun z : Y × Y => (f z.2 : ℝ≥0∞)) := hf.comp measurable_snd
    dsimp only [F]
    rw [hρ, lintegral_halfMix, lintegral_add_left (hf₁.const_mul _),
      lintegral_const_mul _ hf₁, lintegral_const_mul _ hf₂,
      ← lintegral_map hf measurable_fst, ← lintegral_map hf measurable_snd]
    simp
  simp only [hn, htarget]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ((nndist f 0) : ℝ≥0∞))
  · exact fun n => hF.measurable.comp (hg n)
  · intro n
    filter_upwards [] with p
    have hbound (y : Y) : (f y : ℝ≥0∞) ≤ ((nndist f 0) : ℝ≥0∞) := by
      exact_mod_cast (show f y ≤ nndist f 0 from BoundedContinuousFunction.NNReal.upper_bound f y)
    calc
      F (g n p) ≤ (1 / 2 : ℝ≥0∞) * ((nndist f 0) : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * ((nndist f 0) : ℝ≥0∞) :=
        add_le_add (mul_le_mul_right (hbound _) _) (mul_le_mul_right (hbound _) _)
      _ = _ := by rw [← add_mul, half_add_half, one_mul]
  · simp
  · exact Eventually.of_forall fun p => hF.continuousAt.tendsto.comp (hlim p)

end OTSensitivity.MaxFun

open OTSensitivity.MaxFun in
theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴]
    [BorelSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (ν ν₁ ν₂ : Measure 𝒴) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    RWPI.SqrtLasso.transportCost k ν ((1 / 2 : ℝ≥0∞) • ν₁ + (1 / 2 : ℝ≥0∞) • ν₂) ≤
      ∫⁻ p, RWPI.SqrtLasso.transportCost k ν
          ((1 / 2 : ℝ≥0∞) • Measure.dirac p.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac p.2) ∂(ν₁.prod ν₂) := by
  let := upgradeIsCompletelyMetrizable 𝒴
  have : Nonempty 𝒴 := nonempty_of_isProbabilityMeasure ν
  let σ := ν₁.prod ν₂
  let V (p : 𝒴 × 𝒴) := RWPI.SqrtLasso.transportCost k ν (twoPoint p)
  let ρ : ProbabilityMeasure 𝒴 :=
    ⟨(1 / 2 : ℝ≥0∞) • ν₁ + (1 / 2 : ℝ≥0∞) • ν₂, isProbabilityMeasure_halfMix _ _⟩
  let ν₀ : ProbabilityMeasure 𝒴 := ⟨ν, inferInstance⟩
  change RWPI.SqrtLasso.transportCost k (ν₀ : Measure 𝒴) (ρ : Measure 𝒴) ≤ ∫⁻ p, V p ∂σ
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hδ' : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := by exact_mod_cast hδ
  choose g κ hg hκ hdist hcoupling using
    fun n => approximate_couplings k ν (r n) (hr n) (δ : ℝ≥0∞) hδ'
  let π (n : ℕ) : ProbabilityMeasure (𝒴 × 𝒴) :=
    ⟨σ.bind (κ n), isProbabilityMeasure_bind (hκ n).aemeasurable
      (Eventually.of_forall fun p => (hcoupling n p).1)⟩
  have hlim (p : 𝒴 × 𝒴) : Tendsto (fun n => g n p) atTop (𝓝 p) := by
    have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2r : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
      simpa using hr₀.const_mul (2 : ℝ)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h2r.eventually_lt_const hε] with n hn using (hdist n p).trans_lt hn
  have hfst (n : ℕ) : (π n : Measure (𝒴 × 𝒴)).map Prod.fst = ν := by
    ext B hB
    change (σ.bind (κ n)).map Prod.fst B = ν B
    rw [Measure.map_apply measurable_fst hB,
      Measure.bind_apply (hB.preimage measurable_fst) (hκ n).aemeasurable]
    have heq (p : 𝒴 × 𝒴) : κ n p (Prod.fst ⁻¹' B) = ν B := by
      rw [← Measure.map_apply measurable_fst hB, (hcoupling n p).2.1]
    simp only [heq, lintegral_const, measure_univ, mul_one]
  have hbound (n : ℕ) :
      (∫⁻ z, k z.1 z.2 ∂(π n : Measure (𝒴 × 𝒴))) ≤ (∫⁻ p, V p ∂σ) + δ := by
    calc
      _ ≤ ∫⁻ p, ∫⁻ z, k z.1 z.2 ∂κ n p ∂σ := Measure.lintegral_bind_le _ _ _
      _ ≤ ∫⁻ p, V p + δ ∂σ := lintegral_mono fun p => (hcoupling n p).2.2.2
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine cost_le_of_weak_limit k hk.1 ν₀ ρ
    (fun n => (π n).map measurable_snd.aemeasurable) ?_ π hfst
    (fun n => (ProbabilityMeasure.toMeasure_map (π n) measurable_snd.aemeasurable).symm) _ hbound
  exact tendsto_averaged_marginals ν₁ ν₂ g hg hlim ρ rfl π κ hκ (fun _ => rfl)
    (fun n p => (hcoupling n p).2.2.1)
