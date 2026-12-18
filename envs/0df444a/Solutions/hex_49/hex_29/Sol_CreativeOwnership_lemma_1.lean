-- Prove2me | solution 1 for CreativeOwnership.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:23:37.734978+00:00
-- url     : https://prove2.me/submissions/6a70ead5-724e-49f8-82be-0759b37f5ae2

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Theorems.hex_58.hex_1f.Thm_CreativeOwnership_lemma_3

open MeasureTheory Filter CreativeOwnership
open scoped Pointwise

lemma L1_ball_subset_hull {d : ℕ} (S : Set (Creation d)) (hS : S.Finite) (hne : S.Nonempty)
    (ρ : ℝ) (h : ∀ u : Creation d, ‖u‖ = 1 → ∃ x ∈ S, ρ ≤ inner ℝ u x) :
    Metric.closedBall 0 ρ ⊆ convexHull ℝ S := by
  intro y hy
  by_contra hy'
  obtain ⟨f, c, hfa, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (show IsClosed (convexHull ℝ S) from (hS.isCompact_convexHull ℝ).isClosed) hy'
  set w : Creation d := (InnerProductSpace.toDual ℝ (Creation d)).symm f with hwdef
  have hw : ∀ z, inner ℝ w z = f z := fun z => by
    rw [hwdef, InnerProductSpace.toDual_symm_apply]
  obtain ⟨x0, hx0⟩ := hne
  have hwne : w ≠ 0 := by
    intro h0
    have h1 := hfa x0 (subset_convexHull ℝ S hx0)
    rw [← hw, h0, inner_zero_left] at h1 hfy
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  obtain ⟨x, hxS, hx⟩ := h (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hwpos.ne'])
  rw [real_inner_smul_left] at hx
  have h1 : ρ * ‖w‖ ≤ inner ℝ w x := by
    have := mul_le_mul_of_nonneg_right hx hwpos.le
    rwa [mul_comm (‖w‖⁻¹ * inner ℝ w x), ← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul] at this
  have h2 := hfa x (subset_convexHull ℝ S hxS)
  have h3 : inner ℝ w y ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
  have hy2 : ‖y‖ ≤ ρ := by simpa using hy
  rw [← hw] at h2 hfy
  nlinarith

lemma L1_cap_pos {d : ℕ} (hd : 1 ≤ d) (v : Creation d) (hv : ‖v‖ = 1) (θ : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1/4) :
    0 < (volume : Measure (Creation d)).toSphere
      (Subtype.val ⁻¹' (Metric.sphere (0 : Creation d) 1 ∩ Metric.ball v θ)) := by
  have hmeas : MeasurableSet (Subtype.val ⁻¹' (Metric.sphere (0 : Creation d) 1 ∩ Metric.ball v θ) :
      Set (Metric.sphere (0 : Creation d) 1)) :=
    measurable_subtype_coe (Metric.isClosed_sphere.measurableSet.inter
      Metric.isOpen_ball.measurableSet)
  rw [Measure.toSphere_apply' _ hmeas, Subtype.image_preimage_coe]
  have hsub : Metric.ball ((1/2 : ℝ) • v) (θ / 8) ⊆
      Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : Creation d) 1 ∩
        (Metric.sphere (0 : Creation d) 1 ∩ Metric.ball v θ)) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hvh : ‖(1/2 : ℝ) • v‖ = 1/2 := by rw [norm_smul, hv]; norm_num
    have hn1 : |‖x‖ - 1/2| < θ / 8 := by
      rw [← hvh]; exact lt_of_le_of_lt (abs_norm_sub_norm_le x _) hx
    rw [abs_lt] at hn1
    have hxpos : 0 < ‖x‖ := by linarith
    rw [Set.mem_smul]
    refine ⟨‖x‖, ⟨hxpos, by linarith⟩, ‖x‖⁻¹ • x, ?_, ?_⟩
    · have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Creation d) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
      refine ⟨hs, hs, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have e1 : ‖x‖⁻¹ • x - v = ‖x‖⁻¹ • ((1 - 2 * ‖x‖) • x) + (2 : ℝ) • (x - (1/2 : ℝ) • v) := by
        have hk : ‖x‖⁻¹ * (1 - 2 * ‖x‖) + 2 = ‖x‖⁻¹ := by field_simp; ring
        conv_lhs => rw [← hk]
        module
      rw [e1]
      calc ‖‖x‖⁻¹ • ((1 - 2 * ‖x‖) • x) + (2 : ℝ) • (x - (1/2 : ℝ) • v)‖
          ≤ ‖‖x‖⁻¹ • ((1 - 2 * ‖x‖) • x)‖ + ‖(2 : ℝ) • (x - (1/2 : ℝ) • v)‖ := norm_add_le _ _
        _ = |1 - 2 * ‖x‖| + 2 * ‖x - (1/2 : ℝ) • v‖ := by
            rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_two]
            field_simp
        _ < θ := by
            have : |1 - 2 * ‖x‖| < θ / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
            linarith
    · rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hball : 0 < volume (Metric.ball ((1/2 : ℝ) • v) (θ / 8)) :=
    Metric.measure_ball_pos _ _ (by positivity)
  refine ENNReal.mul_pos ?_ (lt_of_lt_of_le hball (measure_mono hsub)).ne'
  simp only [finrank_euclideanSpace_fin, ne_eq, Nat.cast_eq_zero]
  omega

lemma L1_unit {d : ℕ} (hd : 1 ≤ d) : ∃ e : Creation d, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩

lemma L1_quantile {d : ℕ} (hd : 1 ≤ d) (μ : Measure (Creation d)) [IsProbabilityMeasure μ]
    (hdens : HasPositiveDensity μ) (hlt : HasLightTails μ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (μ {x | r < ‖x‖}).toReal = q ∧ (q < 1 → 0 < r) := by
  obtain ⟨f, hf, hfpos, hμf⟩ := hdens
  have hsing : μ {0} = 0 := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [hμf]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  have hset : {x : Creation d | (0 : ℝ) < ‖x‖} = ({0} : Set (Creation d))ᶜ := by
    ext x; simp [norm_pos_iff]
  have hF0' : μ {x : Creation d | (0 : ℝ) < ‖x‖} = 1 := by
    rw [hset, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), hsing]
    simp
  rcases hq1.eq_or_lt with h1 | h1
  · refine ⟨0, le_rfl, ?_, fun h => absurd h1 h.ne⟩
    rw [hF0', h1]; simp
  set G : ℝ → ℝ := fun t => (μ {x : Creation d | t < ‖x‖}).toReal with hG
  have hmeasS : ∀ a : ℝ, MeasurableSet {x : Creation d | a < ‖x‖} :=
    fun a => measurableSet_lt measurable_const measurable_norm
  have Gpos : ∀ t, 0 < G t := by
    intro t
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [hμf, ne_eq, withDensity_apply_eq_zero' hf.aemeasurable]
    have huniv : {x | f x ≠ 0} = Set.univ := by
      ext x; simp [(hfpos x).ne']
    rw [huniv, Set.univ_inter]
    obtain ⟨e, he⟩ := L1_unit hd
    apply (IsOpen.measure_pos volume (isOpen_lt continuous_const continuous_norm)
      ⟨(|t| + 1) • e, ?_⟩).ne'
    show t < ‖(|t| + 1) • e‖
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self t]
  have Ganti : ∀ s t, s ≤ t → G t ≤ G s := by
    intro s t hst
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun x hx => by
      simp only [Set.mem_setOf_eq] at hx ⊢; linarith))
  have Gcont : ContinuousOn G (Set.Ioi 0) := by
    have hcc : ConcaveOn ℝ (Set.Ici 0)
        (fun t : ℝ => Real.log (μ {x : Creation d | t < ‖x‖}).toReal) := hlt
    have hc := hcc.continuousOn_interior
    rw [interior_Ici] at hc
    exact (Real.continuous_exp.comp_continuousOn hc).congr
      (fun t _ => (Real.exp_log (Gpos t)).symm)
  -- a point with G a > q
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ q < G a := by
    have hm : Monotone (fun m : ℕ => {x : Creation d | 1 / ((m : ℝ) + 1) < ‖x‖}) := by
      intro m m' hmm x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      refine lt_of_le_of_lt ?_ hx
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmm 1
    have hU : (⋃ m : ℕ, {x : Creation d | 1 / ((m : ℝ) + 1) < ‖x‖}) =
        {x : Creation d | (0 : ℝ) < ‖x‖} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm⟩; exact lt_trans (by positivity) hm
      · intro hx; exact exists_nat_one_div_lt hx
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [hU, hF0'] at ht
    have hq' : ENNReal.ofReal q < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr h1
    obtain ⟨m, hm'⟩ := (ht.eventually (lt_mem_nhds hq')).exists
    refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
    simp only [Function.comp_apply] at hm'
    rw [hG]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hq0.le (measure_ne_top _ _)).mp hm'
  -- a point with G b < q
  obtain ⟨b, hb⟩ : ∃ b : ℝ, G b < q := by
    have hm : Antitone (fun m : ℕ => {x : Creation d | (m : ℝ) < ‖x‖}) := by
      intro m m' hmm x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      exact lt_of_le_of_lt (by exact_mod_cast hmm) hx
    have hI : (⋂ m : ℕ, {x : Creation d | (m : ℝ) < ‖x‖}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact ⟨m, hm⟩
    have ht := tendsto_measure_iInter_atTop (μ := μ) (fun m => (hmeasS _).nullMeasurableSet) hm
      ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at ht
    have hq' : (0 : ENNReal) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
    obtain ⟨m, hm'⟩ := (ht.eventually (gt_mem_nhds hq')).exists
    refine ⟨m, ?_⟩
    simp only [Function.comp_apply] at hm'
    rw [hG]
    exact (ENNReal.toReal_lt_of_lt_ofReal hm')
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    linarith [Ganti b a h.le]
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := intermediate_value_Icc' hab
    (Gcont.mono (fun t ht => lt_of_lt_of_le ha0 ht.1)) ⟨hb.le, ha.le⟩
  exact ⟨r, (ha0.trans_le har).le, hr, fun _ => ha0.trans_le har⟩

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, X n ω ∈ (1 + ε) • convexHull ℝ (corpus X n ω) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · subst hd0
    refine Filter.Eventually.of_forall (fun ω => ⟨1, fun n hn => ?_⟩)
    have h0 : X n ω = (1 + ε) • X 0 ω := Subsingleton.elim _ _
    rw [h0]
    apply Set.smul_mem_smul_set
    apply subset_convexHull
    exact ⟨0, Set.mem_Iio.mpr (by omega), rfl⟩
  have hXm := hX.measurable
  set μ := P.map (X 0) with hμ
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hXm 0).aemeasurable
  have hmeasS : ∀ a : ℝ, MeasurableSet {x : Creation d | a < ‖x‖} :=
    fun a => measurableSet_lt measurable_const measurable_norm
  have hPμ' : ∀ n (B : Set (Creation d)), MeasurableSet B → P (X n ⁻¹' B) = μ B := by
    intro n B hB
    rw [hμ, Measure.map_apply (hXm 0) hB]
    exact (hX.identDistrib n).measure_mem_eq hB
  -- parameters
  set θ : ℝ := ε / (4 * (1 + ε)) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1/4 := by rw [hθdef, div_le_iff₀ (by positivity)]; linarith
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have harith : 1 + δ ≤ (1 + ε) * (1 - 2 * θ ^ 2) := by
    have h1 : (1 + ε) * θ = ε / 4 := by rw [hθdef]; field_simp
    nlinarith [h1, hθ1, hε, hθ0]
  have hθ2 : 0 ≤ 1 - 2 * θ ^ 2 := by nlinarith
  -- finite cover of the sphere
  obtain ⟨V, hVs, hVfin, hVcov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : Creation d) 1) hθ0
  set A : Creation d → Set (Creation d) := fun v => Metric.sphere 0 1 ∩ Metric.ball v θ with hAdef
  have hAm : ∀ v, MeasurableSet (A v) := fun v =>
    Metric.isClosed_sphere.measurableSet.inter Metric.isOpen_ball.measurableSet
  obtain ⟨c, hc, hcond⟩ := hult.2
  set κ : Creation d → ENNReal :=
    fun v => ENNReal.ofReal c * (volume : Measure (Creation d)).toSphere (Subtype.val ⁻¹' A v)
    with hκdef
  have hκpos : ∀ v ∈ V, 0 < (κ v).toReal := by
    intro v hv
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hVs hv)
    refine ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
      (L1_cap_pos hd1 v hv1 θ hθ0 hθ1).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))
  set K : ℝ := 4 * ∑ v ∈ hVfin.toFinset, ((κ v).toReal)⁻¹ + 1 with hKdef
  have hsum0 : 0 ≤ ∑ v ∈ hVfin.toFinset, ((κ v).toReal)⁻¹ :=
    Finset.sum_nonneg (fun v _ => inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hK : 0 < K := by positivity
  have hKκ : ∀ v ∈ V, 4 ≤ K * (κ v).toReal := by
    intro v hv
    have hle : ((κ v).toReal)⁻¹ ≤ ∑ v ∈ hVfin.toFinset, ((κ v).toReal)⁻¹ :=
      Finset.single_le_sum (f := fun v => ((κ v).toReal)⁻¹)
        (fun v _ => inv_nonneg.mpr ENNReal.toReal_nonneg) (hVfin.mem_toFinset.mpr hv)
    have hp := hκpos v hv
    have : 4 * ((κ v).toReal)⁻¹ * (κ v).toReal = 4 := by field_simp
    nlinarith
  set q : ℕ → ℝ := fun m => K * Real.log m / m with hqdef
  have hrex : ∀ m, 0 < q m ∧ q m ≤ 1 → ∃ r : ℝ, 0 ≤ r ∧ (μ {x | r < ‖x‖}).toReal = q m ∧
      (q m < 1 → 0 < r) := fun m h =>
    L1_quantile hd1 μ hX.positiveDensity hult.1 (q m) h.1 h.2
  classical
  set r : ℕ → ℝ := fun m => if h : 0 < q m ∧ q m ≤ 1 then Classical.choose (hrex m h) else 0
    with hrdef
  have hrspec : ∀ m, 0 < q m → q m ≤ 1 →
      0 ≤ r m ∧ (μ {x | r m < ‖x‖}).toReal = q m ∧ (q m < 1 → 0 < r m) := by
    intro m h1 h2
    have h := Classical.choose_spec (hrex m ⟨h1, h2⟩)
    simp only [hrdef, dif_pos (show 0 < q m ∧ q m ≤ 1 from ⟨h1, h2⟩)]
    exact h
  have hr : ∀ n : ℕ, 0 < K * Real.log n / n → K * Real.log n / n ≤ 1 →
      0 ≤ r n ∧ (P {ω | r n < ‖X 0 ω‖}).toReal = K * Real.log n / n := by
    intro n h1 h2
    obtain ⟨a1, a2, -⟩ := hrspec n h1 h2
    refine ⟨a1, ?_⟩
    have : P {ω | r n < ‖X 0 ω‖} = μ {x | r n < ‖x‖} := hPμ' 0 _ (hmeasS _)
    rw [this]; exact a2
  have L3 := CreativeOwnership.lemma_3 P X hX hult K hK r hr δ hδ
  -- eventually 0 < q m ≤ 1/2
  have hev : ∀ᶠ m : ℕ in atTop, 0 < q m ∧ q m ≤ 1 / 2 := by
    have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ ((1:ℝ)/2 - 1)) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)).comp tendsto_natCast_atTop_atTop
      have e : (1:ℝ)/2 - 1 = -(1/2) := by norm_num
      rw [e]; exact this
    have hpos : (0 : ℝ) < 1 / (4 * K) := by positivity
    filter_upwards [ht.eventually (gt_mem_nhds hpos), eventually_ge_atTop 2] with m hm hm2
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨?_, ?_⟩
    · have : 0 < Real.log m := Real.log_pos (by linarith)
      exact div_pos (mul_pos hK this) hm0
    · have hlog : Real.log m ≤ (m : ℝ) ^ ((1:ℝ)/2) / (1/2) :=
        Real.log_le_rpow_div hm0.le (by norm_num)
      have hb : q m ≤ K / (1/2) * (m : ℝ) ^ ((1:ℝ)/2 - 1) := by
        rw [Real.rpow_sub_one hm0.ne']
        have h1 : K * Real.log m ≤ K * ((m : ℝ) ^ ((1:ℝ)/2) / (1/2)) :=
          mul_le_mul_of_nonneg_left hlog hK.le
        calc q m = K * Real.log m / m := rfl
          _ ≤ K * ((m : ℝ) ^ ((1:ℝ)/2) / (1/2)) / m := div_le_div_of_nonneg_right h1 hm0.le
          _ = K / (1/2) * ((m : ℝ) ^ ((1:ℝ)/2) / m) := by ring
      calc q m ≤ K / (1/2) * (m : ℝ) ^ ((1:ℝ)/2 - 1) := hb
        _ ≤ K / (1/2) * (1 / (4 * K)) := by gcongr
        _ = 1 / 2 := by field_simp; ring
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  set N2 := N1 + 1
  -- coverage events
  set B : ℕ → Creation d → Set (Creation d) :=
    fun n v => {x : Creation d | r (n + 1) ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ A v} with hBdef
  have hBm : ∀ n v, MeasurableSet (B n v) := fun n v =>
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurable_norm.inv.smul measurable_id) (hAm v))
  set Bad : ℕ → Set Ω := fun n =>
    ⋃ v ∈ hVfin.toFinset, ⋂ i ∈ Finset.range n, X i ⁻¹' (B n v)ᶜ with hBaddef
  have hone : ∀ n, N2 ≤ n → ∀ v ∈ V,
      P (⋂ i ∈ Finset.range n, X i ⁻¹' (B n v)ᶜ) ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1) ^ 2) := by
    intro n hn v hv
    obtain ⟨hq0, hq1⟩ := hN1 (n + 1) (by omega)
    obtain ⟨hR0, hRq, hRpos'⟩ := hrspec (n + 1) hq0 (by linarith)
    have hRpos := hRpos' (by linarith)
    rw [hX.indep.measure_inter_preimage_eq_mul (Finset.range n)
      (fun i _ => (hBm n v).compl)]
    have hfac : ∀ i ∈ Finset.range n, P (X i ⁻¹' (B n v)ᶜ) = μ (B n v)ᶜ :=
      fun i _ => hPμ' i _ (hBm n v).compl
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
    -- lower bound on μ (B n v)
    have hlow : κ v * ENNReal.ofReal (q (n + 1)) ≤ μ (B n v) := by
      have h1 := hcond (r (n + 1)) hRpos (A v) Set.inter_subset_left (hAm v)
      have h2 : ENNReal.ofReal (q (n + 1)) ≤ μ {x | r (n + 1) ≤ ‖x‖} := by
        rw [← hRq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact measure_mono (fun x (hx : r (n + 1) < ‖x‖) => (show r (n + 1) ≤ ‖x‖ from le_of_lt hx))
      calc κ v * ENNReal.ofReal (q (n + 1)) ≤ κ v * μ {x | r (n + 1) ≤ ‖x‖} := by gcongr
        _ ≤ μ (B n v) := h1
    set p := (μ (B n v)).toReal with hpdef
    have hp : (κ v).toReal * q (n + 1) ≤ p := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0.le] at this
    have hp1 : p ≤ 1 := by
      rw [hpdef]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hcomp : μ (B n v)ᶜ = ENNReal.ofReal (1 - p) := by
      rw [prob_compl_eq_one_sub (hBm n v), ← ENNReal.ofReal_toReal (measure_ne_top μ (B n v)),
        ← hpdef, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (ENNReal.toReal_nonneg)]
    rw [hcomp, ← ENNReal.ofReal_pow (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    -- (1-p)^n ≤ exp(-p n) ≤ 1/(n+1)^2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    set L := Real.log ((n : ℝ) + 1) with hLdef
    have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
    have hqv : q (n + 1) = K * L / ((n : ℝ) + 1) := by
      simp only [hqdef, hLdef]; push_cast; ring
    have hpL : 4 * L ≤ p * ((n : ℝ) + 1) := by
      have h4 := hKκ v hv
      have : (κ v).toReal * q (n + 1) * ((n : ℝ) + 1) = (κ v).toReal * K * L := by
        rw [hqv]; field_simp
      nlinarith [hp, hL0]
    have hpn : 2 * L ≤ p * n := by
      have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
      nlinarith
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
      _ = Real.exp (-(p * n)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / ((n : ℝ) + 1) ^ 2 := by
          rw [show -(2 * L) = -Real.log (((n : ℝ) + 1) ^ 2) by rw [Real.log_pow]; push_cast; ring,
            Real.exp_neg, Real.exp_log (by positivity), one_div]
  set s : ℕ → Set Ω := fun n => if N2 ≤ n then Bad n else ∅ with hsdef
  set b : ℕ → ℝ := fun n => (hVfin.toFinset.card : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)) ^ 2) with hbdef
  have hbsum : Summable b :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  have hs_le : ∀ n, P (s n) ≤ ENNReal.ofReal (b n) := by
    intro n
    by_cases hn : N2 ≤ n
    · simp only [hsdef, if_pos hn, hBaddef]
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ v ∈ hVfin.toFinset, P (⋂ i ∈ Finset.range n, X i ⁻¹' (B n v)ᶜ)
          ≤ ∑ v ∈ hVfin.toFinset, ENNReal.ofReal (1 / ((n:ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum (fun v hv => hone n hn v (hVfin.mem_toFinset.mp hv))
        _ = ENNReal.ofReal (b n) := by
            rw [Finset.sum_const, nsmul_eq_mul, hbdef]
            simp only
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
            push_cast; rfl
    · simp [hsdef, if_neg hn]
  have htsum : (∑' n, P (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hbsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [L3, ae_eventually_notMem htsum] with ω h3 hbad
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h3.and hbad).and (eventually_ge_atTop N2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hnorm, hnb⟩, hnN2⟩ := hN n hn
  have hnb' : ω ∉ Bad n := by simpa [hsdef, if_pos hnN2] using hnb
  have hcov : ∀ v ∈ V, ∃ i < n, X i ω ∈ B n v := by
    intro v hv
    by_contra hcon
    push Not at hcon
    apply hnb'
    simp only [hBaddef, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨v, hVfin.mem_toFinset.mpr hv, fun i hi => hcon i (Finset.mem_range.mp hi)⟩
  obtain ⟨hq0, hq1⟩ := hN1 (n + 1) (by omega)
  obtain ⟨hR0, -, hRpos'⟩ := hrspec (n + 1) hq0 (by linarith)
  have hRpos := hRpos' (by linarith)
  set R := r (n + 1) with hRdef
  set ρ := R * (1 - 2 * θ ^ 2) with hρdef
  have hclaim : ∀ u : Creation d, ‖u‖ = 1 → ∃ x ∈ corpus X n ω, ρ ≤ inner ℝ u x := by
    intro u hu
    have hus : u ∈ Metric.sphere (0 : Creation d) 1 := mem_sphere_zero_iff_norm.mpr hu
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (hVcov hus)
    obtain ⟨i, hi, hB1, hB2⟩ := hcov v hv
    set y := X i ω
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hRpos hB1
    set w := ‖y‖⁻¹ • y with hwdef
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hB2.1
    have hwv : ‖w - v‖ < θ := by
      have := hB2.2; rwa [Metric.mem_ball, dist_eq_norm] at this
    have huv' : ‖u - v‖ < θ := by rwa [Metric.mem_ball, dist_eq_norm] at huv
    have huw : ‖u - w‖ < 2 * θ := by
      calc ‖u - w‖ = ‖(u - v) - (w - v)‖ := by congr 1; abel
        _ ≤ ‖u - v‖ + ‖w - v‖ := norm_sub_le _ _
        _ < 2 * θ := by linarith
    have hinner : inner ℝ u w = 1 - ‖u - w‖ ^ 2 / 2 := by
      have := norm_sub_sq_real u w
      rw [hu, hw1] at this
      linarith
    have hyw : y = ‖y‖ • w := by rw [hwdef, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
    have huy : inner ℝ u y = ‖y‖ * inner ℝ u w := by
      conv_lhs => rw [hyw]
      rw [real_inner_smul_right]
    refine ⟨y, ⟨i, Set.mem_Iio.mpr hi, rfl⟩, ?_⟩
    rw [huy, hinner]
    have hsq : ‖u - w‖ ^ 2 ≤ 4 * θ ^ 2 := by
      have := norm_nonneg (u - w)
      nlinarith
    have h1 : 1 - 2 * θ ^ 2 ≤ 1 - ‖u - w‖ ^ 2 / 2 := by linarith
    calc ρ = R * (1 - 2 * θ ^ 2) := rfl
      _ ≤ ‖y‖ * (1 - 2 * θ ^ 2) := mul_le_mul_of_nonneg_right hB1 hθ2
      _ ≤ ‖y‖ * (1 - ‖u - w‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 hy0.le
  have hne : (corpus X n ω).Nonempty := ⟨X 0 ω, 0, Set.mem_Iio.mpr (by omega), rfl⟩
  have hfin : (corpus X n ω).Finite := (Set.finite_Iio n).image _
  have hball := L1_ball_subset_hull (corpus X n ω) hfin hne ρ hclaim
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  refine Set.mem_smul_set.mpr ⟨(1 + ε)⁻¹ • X n ω, hball ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h1ε, inv_mul_le_iff₀ h1ε]
    calc ‖X n ω‖ ≤ (1 + δ) * R := hnorm
      _ ≤ (1 + ε) * (1 - 2 * θ ^ 2) * R := mul_le_mul_of_nonneg_right harith hR0
      _ = (1 + ε) * ρ := by rw [hρdef]; ring
  · rw [smul_smul, mul_inv_cancel₀ h1ε.ne', one_smul]
