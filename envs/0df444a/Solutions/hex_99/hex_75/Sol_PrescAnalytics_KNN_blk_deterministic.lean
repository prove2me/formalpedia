-- Prove2me | solution 1 for PrescAnalytics.KNN.blk_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:42.551419+00:00
-- url     : https://prove2.me/submissions/83132033-92af-41d3-be40-7692bdfe45f4

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks
import Theorems.hex_c6.hex_f4.Thm_PrescAnalytics_KNN_blk_asymptotics
import Theorems.hex_9e.hex_e4.Thm_PrescAnalytics_KNN_qRad_tIdx_props

open MeasureTheory ProbabilityTheory Filter Topology

namespace PrescAnalytics.KNN.Aux_blk_deterministic

theorem bias {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_int : Integrable (fun p => g p.2) μ)
    (x : EuclideanSpace ℝ (Fin dx)) (L ε : ℝ) (hε : 0 < ε)
    (hpos : ∀ r : ℝ, 0 < r → 0 < (μ.map Prod.fst) (Metric.closedBall x r))
    (hlim : Tendsto (fun r : ℝ => (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ) /
          ((μ.map Prod.fst) (Metric.closedBall x r)).toReal) (𝓝[>] 0) (𝓝 L)) :
    ∃ ρ > 0, ∀ r : ℝ, 0 ≤ r → r < ρ →
      (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ)
          ≤ (L + ε) * (μ (Prod.fst ⁻¹' Metric.closedBall x r)).toReal ∧
      (∫ p in Prod.fst ⁻¹' Metric.ball x r, g p.2 ∂μ)
          ≤ (L + ε) * (μ (Prod.fst ⁻¹' Metric.ball x r)).toReal := by
  have hev := (tendsto_order.1 hlim).2 (L + ε) (by linarith)
  obtain ⟨ρ, hρ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hΦ : ∀ B, MeasurableSet B → ∫ p in B, (g p.2 - (L + ε)) ∂μ
      = (∫ p in B, g p.2 ∂μ) - (L + ε) * (μ B).toReal := by
    intro B hB
    rw [integral_sub hg_int.integrableOn (integrable_const (L + ε)).integrableOn, setIntegral_const,
      Measure.real_def, smul_eq_mul, mul_comm]
  have hfi : Integrable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
      g p.2 - (L + ε)) μ := hg_int.sub (integrable_const _)
  have hmeasC : ∀ s, MeasurableSet (Prod.fst ⁻¹' Metric.closedBall x s :
      Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) :=
    fun s => measurable_fst Metric.isClosed_closedBall.measurableSet
  have hmeasO : ∀ s, MeasurableSet (Prod.fst ⁻¹' Metric.ball x s :
      Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) :=
    fun s => measurable_fst Metric.isOpen_ball.measurableSet
  -- basic bound on (0, ρ)
  have hbase : ∀ s, 0 < s → s < ρ →
      ∫ p in Prod.fst ⁻¹' Metric.closedBall x s, (g p.2 - (L + ε)) ∂μ ≤ 0 := by
    intro s hs0 hs1
    have h1 := hsub ⟨hs0, hs1⟩
    simp only [Set.mem_ofPred_eq] at h1
    rw [Measure.map_apply measurable_fst Metric.isClosed_closedBall.measurableSet] at h1
    have hF : 0 < (μ (Prod.fst ⁻¹' Metric.closedBall x s)).toReal := by
      have := hpos s hs0
      rw [Measure.map_apply measurable_fst Metric.isClosed_closedBall.measurableSet] at this
      exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
    rw [div_lt_iff₀ hF] at h1
    rw [hΦ _ (hmeasC s)]; linarith
  refine ⟨ρ, hρ, fun r hr0 hr1 => ⟨?_, ?_⟩⟩
  · rcases hr0.lt_or_eq with hr | hr
    · have := hbase r hr hr1; rw [hΦ _ (hmeasC r)] at this; linarith
    · subst hr
      set s : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
        fun n => Prod.fst ⁻¹' Metric.closedBall x (ρ / ((n : ℝ) + 2)) with hs
      have hanti : Antitone s := by
        intro m n hmn
        apply Set.preimage_mono
        apply Metric.closedBall_subset_closedBall
        apply div_le_div_of_nonneg_left hρ.le (by positivity)
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      have hint : (⋂ n, s n) = Prod.fst ⁻¹' Metric.closedBall x 0 := by
        ext p
        simp only [hs, Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall]
        constructor
        · intro h
          by_contra hc
          push Not at hc
          obtain ⟨n, hn⟩ := exists_nat_gt (ρ / dist p.1 x)
          have h2 := h n
          rw [le_div_iff₀ (by positivity)] at h2
          rw [div_lt_iff₀ hc] at hn
          nlinarith
        · intro h n; exact h.trans (by positivity)
      have ht := tendsto_setIntegral_of_antitone (μ := μ) (f := fun p => g p.2 - (L + ε))
        (fun n => hmeasC _) hanti ⟨0, hfi.integrableOn⟩
      rw [hint] at ht
      have hle : ∫ p in Prod.fst ⁻¹' Metric.closedBall x 0, (g p.2 - (L + ε)) ∂μ ≤ 0 :=
        le_of_tendsto' ht fun n => hbase _ (by positivity)
          (div_lt_self hρ (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
      rw [hΦ _ (hmeasC 0)] at hle; linarith
  · rcases hr0.lt_or_eq with hr | hr
    · set s : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
        fun n => Prod.fst ⁻¹' Metric.closedBall x (r - r / ((n : ℝ) + 2)) with hs
      have hmono : Monotone s := by
        intro m n hmn
        apply Set.preimage_mono
        apply Metric.closedBall_subset_closedBall
        have : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) := by
          apply div_le_div_of_nonneg_left hr.le (by positivity)
          have : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith
        linarith
      have hun : (⋃ n, s n) = Prod.fst ⁻¹' Metric.ball x r := by
        ext p
        simp only [hs, Set.mem_iUnion, Set.mem_preimage, Metric.mem_closedBall, Metric.mem_ball]
        constructor
        · rintro ⟨n, hn⟩
          have : 0 < r / ((n : ℝ) + 2) := by positivity
          linarith
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist p.1 x))
          refine ⟨n, ?_⟩
          have hd : 0 < r - dist p.1 x := by linarith
          rw [div_lt_iff₀ hd] at hn
          have : r / ((n : ℝ) + 2) ≤ r - dist p.1 x := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
      have ht := tendsto_setIntegral_of_monotone (μ := μ) (f := fun p => g p.2 - (L + ε))
        (fun n => hmeasC _) hmono hfi.integrableOn
      rw [hun] at ht
      have hle : ∫ p in Prod.fst ⁻¹' Metric.ball x r, (g p.2 - (L + ε)) ∂μ ≤ 0 := by
        refine le_of_tendsto' ht fun n => hbase _ ?_ ?_
        · have : r / ((n : ℝ) + 2) < r := div_lt_self hr (by
            have := Nat.cast_nonneg (α := ℝ) n; linarith)
          linarith
        · have : 0 < r / ((n : ℝ) + 2) := by positivity
          linarith
      rw [hΦ _ (hmeasO r)] at hle; linarith
    · subst hr; simp [Metric.ball_zero]


open Classical in
theorem knn_sub_lex {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (r : ℝ) (t N k : ℕ)
    (hk : k ≤ ((Finset.range N).filter fun i => InLex r t (dist x (xs i)) i).card)
    (i : ℕ) (hrank : knnRank xs x N i < k) : InLex r t (dist x (xs i)) i := by
  by_contra hc
  unfold InLex at hc
  push Not at hc
  have hsub : ((Finset.range N).filter fun i => InLex r t (dist x (xs i)) i) ⊆
      (Finset.range N).filter fun j =>
        dist x (xs j) < dist x (xs i) ∨ (dist x (xs j) = dist x (xs i) ∧ j < i) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    rcases hj.2 with h | ⟨h1, h2⟩
    · left; linarith [hc.1]
    · rcases (hc.1).lt_or_eq with h3 | h3
      · left; linarith
      · right; refine ⟨by rw [h1, h3], ?_⟩
        have := hc.2 h3.symm; omega
  have := Finset.card_le_card hsub
  unfold knnRank at hrank
  omega

open Classical in
theorem int_lex_le {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) (L ε r : ℝ) (t i : ℕ)
    (hb : (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ)
          ≤ (L + ε) * (μ (Prod.fst ⁻¹' Metric.closedBall x r)).toReal ∧
      (∫ p in Prod.fst ⁻¹' Metric.ball x r, g p.2 ∂μ)
          ≤ (L + ε) * (μ (Prod.fst ⁻¹' Metric.ball x r)).toReal) :
    ∫ p, (if InLex r t (dist x p.1) i then g p.2 else 0) ∂μ ≤
      (L + ε) * (if i < t then ((μ.map Prod.fst) (Metric.closedBall x r)).toReal
        else ((μ.map Prod.fst) (Metric.ball x r)).toReal) := by
  by_cases hi : i < t
  · have : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
        if InLex r t (dist x p.1) i then g p.2 else 0) =
        (Prod.fst ⁻¹' Metric.closedBall x r).indicator (fun p => g p.2) := by
      funext p
      simp only [Set.indicator, Set.mem_preimage, Metric.mem_closedBall, InLex, dist_comm p.1 x]
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨h, _⟩) <;> [exact h.le; exact h.le]
      · intro h; rcases h.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hi⟩
    rw [this, integral_indicator (measurable_fst Metric.isClosed_closedBall.measurableSet),
      if_pos hi, Measure.map_apply measurable_fst Metric.isClosed_closedBall.measurableSet]
    exact hb.1
  · have : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
        if InLex r t (dist x p.1) i then g p.2 else 0) =
        (Prod.fst ⁻¹' Metric.ball x r).indicator (fun p => g p.2) := by
      funext p
      simp only [Set.indicator, Set.mem_preimage, Metric.mem_ball, InLex, dist_comm p.1 x]
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact h
        · exact absurd h hi
      · intro h; exact Or.inl h
    rw [this, integral_indicator (measurable_fst Metric.isOpen_ball.measurableSet),
      if_neg hi, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
    exact hb.2

theorem sum_ite_lt (n t : ℕ) (ht : t ≤ n) (c1 c2 : ℝ) :
    ∑ i ∈ Finset.range n, (if i < t then c1 else c2) = t * c1 + ((n : ℝ) - t) * c2 := by
  rw [← Finset.sum_range_add_sum_Ico _ ht]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)),
    Finset.sum_congr rfl (fun i hi => if_neg (by simp only [Finset.mem_Ico] at hi; omega))]
  simp [Nat.cast_sub ht]

theorem arith1 (L ε α n n' t a f K p : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (ht : 0 ≤ t) (hα : 1 < α)
    (hε : 0 < ε) (hL : 0 ≤ L) (hn : n' ≤ α * (1 + ε) * n) (hup : n * a + t * f ≤ n * p + 1)
    (hnp : n * p = (1 + ε) * K) (hK : 1 ≤ ε * K) :
    (L + ε) * (n' * a + t * f) ≤ (L + ε) * α * (1 + ε) * (1 + 2 * ε) * K := by
  have hαε : 1 ≤ α * (1 + ε) := one_le_mul_of_one_le_of_one_le hα.le (by linarith)
  have e1 : n' * a ≤ α * (1 + ε) * n * a := mul_le_mul_of_nonneg_right hn ha
  have e2 : t * f ≤ α * (1 + ε) * (t * f) := le_mul_of_one_le_left (mul_nonneg ht hf) hαε
  have h1 : n' * a + t * f ≤ α * (1 + ε) * (n * a + t * f) := by
    have : α * (1 + ε) * (n * a + t * f) = α * (1 + ε) * n * a + α * (1 + ε) * (t * f) := by ring
    linarith
  have h2 : n * a + t * f ≤ (1 + 2 * ε) * K := by linarith
  have hLe : 0 ≤ L + ε := by linarith
  have h3 : n' * a + t * f ≤ α * (1 + ε) * ((1 + 2 * ε) * K) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  calc (L + ε) * (n' * a + t * f) ≤ (L + ε) * (α * (1 + ε) * ((1 + 2 * ε) * K)) :=
        mul_le_mul_of_nonneg_left h3 hLe
    _ = (L + ε) * α * (1 + ε) * (1 + 2 * ε) * K := by ring

theorem arith2 (k K W Q α : ℝ) (hk : 0 < k) (hW : W ≤ Q * K) (hQ : 0 ≤ Q) (hK : K ≤ α * k) :
    k⁻¹ * W ≤ Q * α := by
  rw [inv_mul_le_iff₀ hk]
  calc W ≤ Q * K := hW
    _ ≤ Q * (α * k) := mul_le_mul_of_nonneg_left hK hQ
    _ = k * (Q * α) := by ring

end PrescAnalytics.KNN.Aux_blk_deterministic

open PrescAnalytics.KNN PrescAnalytics.KNN.Aux_blk_deterministic

open Classical in
theorem solution {Ω : Type*} {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) (x : EuclideanSpace ℝ (Fin dx)) (L : ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < (μ.map Prod.fst) (Metric.closedBall x r))
    (hlim : Tendsto (fun r : ℝ => (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ) /
          ((μ.map Prod.fst) (Metric.closedBall x r)).toReal) (𝓝[>] 0) (𝓝 L))
    (ω : Ω) (hgood : ∀ᶠ j in atTop, BlkGood μ S g C δ α ε x j ω) :
    ∀ᶠ N in atTop, weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
      ≤ α ^ 2 * (1 + ε) * (1 + 2 * ε) * (L + ε) + α * ε := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨hblk1, hblkmono, hblktend, -, hkmono, hev, hmass, -⟩ :=
    blk_asymptotics C δ α ε hC hδ0 hδ1 hα hε
  have hL : 0 ≤ L := by
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun r => ?_)
    exact div_nonneg (integral_nonneg fun p => hg_nn _) ENNReal.toReal_nonneg
  obtain ⟨ρ, hρ, hbias⟩ := bias μ g hg_int x L ε hε hpos hlim
  have hFρ : 0 < ((μ.map Prod.fst) (Metric.closedBall x (ρ / 2))).toReal :=
    ENNReal.toReal_pos (hpos _ (by positivity)).ne' (measure_ne_top _ _)
  have hev2 : ∀ᶠ j in atTop, blkMass C δ α ε j <
      min 1 ((μ.map Prod.fst) (Metric.closedBall x (ρ / 2))).toReal :=
    (tendsto_order.1 hmass).2 _ (lt_min one_pos hFρ)
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (hev.and (hev2.and hgood))
  filter_upwards [eventually_ge_atTop (max 1 (blk α J0))] with N hN
  have hex : ∃ j, N < blk α (j + 1) := by
    obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hblktend.eventually_gt_atTop N)
    exact ⟨j0, hj0 (j0 + 1) (by omega)⟩
  set j := Nat.find hex with hjdef
  have hjN : N < blk α (j + 1) := Nat.find_spec hex
  have hNj : blk α j ≤ N := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos'
    · rw [h0]; simp only [blk, pow_zero, Nat.floor_one]; omega
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min hex (show j' < j by omega)
      rw [hj']; omega
  have hJ : J0 ≤ j := by
    by_contra hc
    have := hblkmono (show j + 1 ≤ J0 by omega)
    omega
  obtain ⟨⟨hratio, hKle, hεK, hk1⟩, hp_lt, hgj⟩ := hJ0 j hJ
  -- abbreviations
  set n := blk α j with hn
  set n' := blk α (j + 1) with hn'
  set K := blkK C δ α j with hK
  set k := kSeq C δ N with hk
  set kj := kSeq C δ (blk α j) with hkj
  set p := blkMass C δ α ε j with hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hblk1 j
  have hKpos : (0 : ℝ) < K := by
    by_contra hc; push Not at hc
    have : ε * (K : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hc
    linarith
  have hp0 : 0 < p := by
    simp only [hp, blkMass]; apply div_pos (mul_pos (by linarith) hKpos) (by linarith)
  have hp1 : p < 1 := lt_of_lt_of_le hp_lt (min_le_left _ _)
  have hpF : p ≤ ((μ.map Prod.fst) (Metric.closedBall x (ρ / 2))).toReal :=
    (lt_of_lt_of_le hp_lt (min_le_right _ _)).le
  obtain ⟨hr0, -, -, hrmin, htI⟩ := qRad_tIdx_props (μ.map Prod.fst) x p hp0 hp1
  obtain ⟨htn, -, hup⟩ := htI n
  set r := qRad (μ.map Prod.fst) x p with hr
  set t := tIdx (μ.map Prod.fst) x p n with ht
  have hrρ : r < ρ := by
    have : r ≤ ρ / 2 := hrmin (ρ / 2) (by positivity) (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map Prod.fst) (Metric.closedBall x (ρ / 2)))]
      exact ENNReal.ofReal_le_ofReal hpF)
    linarith
  have hb := hbias r hr0 hrρ
  set a := ((μ.map Prod.fst) (Metric.ball x r)).toReal with ha
  set f := ((μ.map Prod.fst) (Metric.sphere x r)).toReal with hf
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
  have hcB : ((μ.map Prod.fst) (Metric.closedBall x r)).toReal = a + f := by
    rw [← Metric.ball_union_sphere, measure_union (Metric.sphere_disjoint_ball.symm)
      Metric.isClosed_sphere.measurableSet, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
  have htn' : t ≤ n' := htn.trans (by omega)
  -- bound on blkMean
  have hmean : blkMean μ g C δ α ε x j ≤ (L + ε) * ((n' : ℝ) * a + t * f) := by
    unfold blkMean
    calc (∑ i ∈ Finset.range n', ∫ p, (if InBlk μ C δ α ε x j p.1 i then g p.2 else 0) ∂μ)
        ≤ ∑ i ∈ Finset.range n', (L + ε) * (if i < t then
            ((μ.map Prod.fst) (Metric.closedBall x r)).toReal
            else ((μ.map Prod.fst) (Metric.ball x r)).toReal) :=
          Finset.sum_le_sum fun i _ => int_lex_le μ g x L ε r t i hb
      _ = (L + ε) * ((n' : ℝ) * a + t * f) := by
          rw [← Finset.mul_sum, sum_ite_lt n' t htn', hcB]; ring
  have hmean2 : blkMean μ g C δ α ε x j ≤ (L + ε) * α * (1 + ε) * (1 + 2 * ε) * K := by
    have hnp : (n : ℝ) * p = (1 + ε) * K := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      show (n : ℝ) * ((1 + ε) * (K : ℝ) / (n : ℝ)) = (1 + ε) * K
      field_simp
    exact hmean.trans (arith1 L ε α n n' t a f K p ha0 hf0 (Nat.cast_nonneg _) hα hε hL hratio hup hnp hεK)
  -- kNN set inside the threshold set
  have hcount : k ≤ ((Finset.range N).filter fun i =>
      InLex r t (dist x ((fun i => (S i ω).1) i)) i).card := by
    have h1 : k ≤ K := hkmono hjN.le
    have h2 := hgj.1
    have h3 : ((Finset.range n).filter fun i => InBlk μ C δ α ε x j (S i ω).1 i) ⊆
        ((Finset.range N).filter fun i => InLex r t (dist x ((fun i => (S i ω).1) i)) i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, hi.2⟩
    exact h1.trans (h2.trans (Finset.card_le_card h3))
  have hkj1 : (1 : ℝ) ≤ kj := by exact_mod_cast hk1
  have hkjk : (kj : ℝ) ≤ k := by exact_mod_cast hkmono hNj
  have hkpos : (0 : ℝ) < k := by linarith
  set W := ∑ i ∈ Finset.range n', (if InBlk μ C δ α ε x j (S i ω).1 i then g (S i ω).2 else 0)
    with hW
  have hWb : W ≤ ((L + ε) * α * (1 + ε) * (1 + 2 * ε) + ε) * K := by
    have h1 : W < blkMean μ g C δ α ε x j + ε * K := hgj.2.2
    have h2 : ((L + ε) * α * (1 + ε) * (1 + 2 * ε) + ε) * (K : ℝ)
        = (L + ε) * α * (1 + ε) * (1 + 2 * ε) * K + ε * K := by ring
    linarith
  have hwm : weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
      ≤ (k : ℝ)⁻¹ * W := by
    unfold weightedMean
    calc (∑ i ∈ Finset.range N, knnWeight C δ (fun i => (S i ω).1) x N i * g (S i ω).2)
        ≤ ∑ i ∈ Finset.range N, (k : ℝ)⁻¹ *
            (if InBlk μ C δ α ε x j (S i ω).1 i then g (S i ω).2 else 0) := by
          apply Finset.sum_le_sum
          intro i hi
          unfold knnWeight knnWeightK
          rw [← hk]
          split_ifs with h1 h2
          · exact le_refl _
          · exact absurd (knn_sub_lex _ x r t N k hcount i h1.2) h2
          · rw [zero_mul]; exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hg_nn _)
          · rw [zero_mul, mul_zero]
      _ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
            (if InBlk μ C δ α ε x j (S i ω).1 i then g (S i ω).2 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ (k : ℝ)⁻¹ * W := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
          · intro i _ _; split_ifs <;> [exact hg_nn _; exact le_refl _]
  have hQ : 0 ≤ (L + ε) * α * (1 + ε) * (1 + 2 * ε) + ε := by
    have : 0 ≤ (L + ε) * α * (1 + ε) * (1 + 2 * ε) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith
    linarith
  have hKk : (K : ℝ) ≤ α * k := hKle.trans (mul_le_mul_of_nonneg_left hkjk (by linarith))
  have := arith2 k K W _ α hkpos hWb hQ hKk
  calc weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
      ≤ (k : ℝ)⁻¹ * W := hwm
    _ ≤ ((L + ε) * α * (1 + ε) * (1 + 2 * ε) + ε) * α := this
    _ = α ^ 2 * (1 + ε) * (1 + 2 * ε) * (L + ε) + α * ε := by ring
