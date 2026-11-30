-- Prove2me | solution 1 for EthierKurtz.process_fdd_compactness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:38:31.230901+00:00
-- url     : https://prove2.me/submissions/0e610793-4f22-4038-ac8e-54f57d2a851d

import Mathlib

-- ===== Solutions.EC.Base =====
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EC

variable {d : ℕ}

/-- comparing `E f(U)` and `E f(V)` for bounded Lipschitz `f` -/
lemma integral_lip_diff {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {k : ℕ} (f : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ) {C₀ : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C₀)
    {L : ℝ≥0} (hL : LipschitzWith L f)
    (U V : Ω' → Fin k → EuclideanSpace ℝ (Fin d)) (hU : Measurable U) (hV : Measurable V)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β)
    (hP : ∀ i, P {w | ρ < ‖U w i - V w i‖} ≤ ENNReal.ofReal β) :
    |∫ w, f (U w) ∂P - ∫ w, f (V w) ∂P| ≤ L * ρ + C₀ * (k * β) := by
  have hC0 : 0 ≤ C₀ := le_trans dist_nonneg (hC 0 0)
  have hfc : Continuous f := hL.continuous
  have hbdd : ∀ x, |f x| ≤ |f 0| + C₀ := by
    intro x
    have := hC x 0; rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (f x) (f 0); linarith
  have hint : ∀ W : Ω' → Fin k → EuclideanSpace ℝ (Fin d), Measurable W →
      Integrable (fun w => f (W w)) P := fun W hW =>
    Integrable.of_bound (hfc.measurable.comp hW).aestronglyMeasurable (|f 0| + C₀)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hbdd _)
  set bad : Set Ω' := ⋃ i, {w | ρ < ‖U w i - V w i‖}
  have hbadm : MeasurableSet bad := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (((measurable_pi_apply i).comp hU).sub
      ((measurable_pi_apply i).comp hV)).norm
  have hpt : ∀ w, |f (U w) - f (V w)| ≤ L * ρ + C₀ * bad.indicator 1 w := by
    intro w
    by_cases hw : w ∈ bad
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      have := hC (U w) (V w); rw [Real.dist_eq] at this
      have : 0 ≤ (L : ℝ) * ρ := by positivity
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero, add_zero]
      have hd : dist (U w) (V w) ≤ ρ := by
        refine (dist_pi_le_iff hρ.le).mpr fun i => ?_
        simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hw
        rw [dist_eq_norm]; exact hw i
      have := hL.dist_le_mul (U w) (V w); rw [Real.dist_eq] at this
      calc _ ≤ (L : ℝ) * dist (U w) (V w) := this
        _ ≤ _ := by gcongr
  rw [← integral_sub (hint U hU) (hint V hV)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi2 : Integrable (fun w => C₀ * bad.indicator (1 : Ω' → ℝ) w) P := by
    exact ((integrable_const (1 : ℝ)).indicator hbadm).const_mul C₀
  have hint2 : Integrable (fun w => (L : ℝ) * ρ + C₀ * bad.indicator 1 w) P :=
    (integrable_const _).add hi2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint2
    (ae_of_all _ hpt)).trans ?_
  have hval : ∫ w, ((L : ℝ) * ρ + C₀ * bad.indicator 1 w) ∂P = L * ρ + C₀ * P.real bad := by
    rw [integral_add (integrable_const _) hi2, integral_const, integral_const_mul,
      integral_indicator_one hbadm]
    simp
  rw [hval]
  have hbad : P.real bad ≤ k * β := by
    have h1 : P bad ≤ ∑ i : Fin k, P {w | ρ < ‖U w i - V w i‖} := measure_iUnion_fintype_le _ _
    have h2 : ∑ i : Fin k, P {w | ρ < ‖U w i - V w i‖} ≤ ∑ _i : Fin k, ENNReal.ofReal β :=
      Finset.sum_le_sum fun i _ => hP i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : P bad ≤ ENNReal.ofReal (k * β) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; exact h1.trans h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  nlinarith

/-- dyadic time grid indexed by `ℕ` via pairing -/
noncomputable def tm (j : ℕ) : ℝ≥0 := ((Nat.unpair j).1 : ℝ≥0) / 2 ^ (Nat.unpair j).2

/-- grid point `⌈t 2^J⌉ / 2^J` -/
noncomputable def gi (J : ℕ) (t : ℝ≥0) : ℕ := Nat.pair ⌈(t : ℝ) * 2 ^ J⌉₊ J

lemma tm_gi (J : ℕ) (t : ℝ≥0) : (tm (gi J t) : ℝ) = (⌈(t : ℝ) * 2 ^ J⌉₊ : ℝ) / 2 ^ J := by
  simp [tm, gi, Nat.unpair_pair]

lemma gi_ge (J : ℕ) (t : ℝ≥0) : (t : ℝ) ≤ tm (gi J t) := by
  rw [tm_gi, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma gi_le (J : ℕ) (t : ℝ≥0) : (tm (gi J t) : ℝ) ≤ t + (1 / 2 : ℝ) ^ J := by
  rw [tm_gi, div_le_iff₀ (by positivity), add_mul, div_pow, one_pow,
    div_mul_cancel₀ _ (by positivity)]
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (t : ℝ) * 2 ^ J by positivity)
  linarith

lemma dist_gi (J : ℕ) (t : ℝ≥0) : dist t (tm (gi J t)) ≤ (1 / 2 : ℝ) ^ J := by
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [gi_ge J t])]
  linarith [gi_le J t]

lemma measurable_gi (J : ℕ) : Measurable (gi J) := by
  unfold gi
  exact (measurable_from_nat (f := fun a => Nat.pair a J)).comp
    (Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _))

/-- integer horizon above `t` -/
noncomputable def hor (t : ℝ≥0) : ℕ := ⌈(t : ℝ)⌉₊ + 1

lemma le_hor (t : ℝ≥0) : (t : ℝ) + 1 ≤ hor t := by
  unfold hor; push_cast; linarith [Nat.le_ceil (t : ℝ)]

lemma measurable_hor : Measurable hor := by
  unfold hor
  exact (measurable_from_nat (f := fun a => a + 1)).comp
    (Nat.measurable_ceil.comp measurable_coe_nnreal_real)

end EthierKurtz.EC

end

-- ===== Solutions.EC.Main =====
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EC

theorem fdd_compactness {d : ℕ} (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (htight : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) := by
  classical
  have hXt : ∀ n t, Measurable (X n t) := fun n t => (hXm n).comp (measurable_const.prodMk measurable_id)
  -- moduli of stochastic continuity at the scales `(1/2)^m`
  have hδex : ∀ (N m : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ (N : ℝ≥0) → t ≤ (N : ℝ≥0) →
      dist s t ≤ δ → P n {w | (1 / 2 : ℝ) ^ m < ‖X n t w - X n s w‖} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
    fun N m => hcont N ((1 / 2 : ℝ) ^ m) (by positivity)
  choose δ0 hδ0 hδ0P using hδex
  have hJex : ∀ N m : ℕ, ∃ J : ℕ, ∀ k ≤ m, (1 / 2 : ℝ) ^ J ≤ δ0 N k / 2 := by
    intro N m
    induction m with
    | zero =>
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by have := hδ0 N 0; positivity : 0 < δ0 N 0 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨J, fun k hk => by rw [Nat.le_zero.1 hk]; exact hJ.le⟩
    | succ m ih =>
      obtain ⟨J₁, hJ₁⟩ := ih
      obtain ⟨J₂, hJ₂⟩ := exists_pow_lt_of_lt_one (by have := hδ0 N (m + 1); positivity :
        0 < δ0 N (m + 1) / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max J₁ J₂, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans
          (hJ₁ k (by omega))
      · rw [show k = m + 1 by omega]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hJ₂.le
  choose J hJ using hJex
  set κ : ℝ≥0 → ℕ → ℕ := fun t m => gi (J (hor t) m) t with hκ
  have hhor : ∀ t : ℝ≥0, t ≤ (hor t : ℝ≥0) := by
    intro t; rw [← NNReal.coe_le_coe]; push_cast; linarith [le_hor t]
  have hκN : ∀ t m, tm (κ t m) ≤ (hor t : ℝ≥0) := by
    intro t m
    rw [← NNReal.coe_le_coe]; push_cast
    have h1 := gi_le (J (hor t) m) t
    have h2 : (1 / 2 : ℝ) ^ J (hor t) m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := le_hor t
    simp only [hκ]; linarith
  have hκd : ∀ t m, dist t (tm (κ t m)) ≤ δ0 (hor t) m := by
    intro t m
    have h1 := dist_gi (J (hor t) m) t
    have h2 := hJ (hor t) m m le_rfl
    have h3 := hδ0 (hor t) m
    simp only [hκ]; linarith
  have hκdd : ∀ t m M, m ≤ M → dist (tm (κ t m)) (tm (κ t M)) ≤ δ0 (hor t) m := by
    intro t m M hmM
    have h1 := dist_gi (J (hor t) m) t
    have h2 := dist_gi (J (hor t) M) t
    have h3 := hJ (hor t) m m le_rfl
    have h4 := hJ (hor t) M m hmM
    calc dist (tm (κ t m)) (tm (κ t M)) ≤ dist (tm (κ t m)) t + dist t (tm (κ t M)) :=
          dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm]; simp only [hκ]; linarith
  -- laws on the countable product
  let Φ : ∀ n, Ωs n → (ℕ → EuclideanSpace ℝ (Fin d)) := fun n w j => X n (tm j) w
  have hΦ : ∀ n, Measurable (Φ n) := fun n => measurable_pi_lambda _ fun j => hXt n _
  let νs : ℕ → ProbabilityMeasure (ℕ → EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨(P n).map (Φ n), Measure.isProbabilityMeasure_map (hΦ n).aemeasurable⟩
  -- tightness
  have htightR : ∀ e : ℝ, 0 < e → ∃ Kc : Set (ℕ → EuclideanSpace ℝ (Fin d)), IsCompact Kc ∧
      ∀ n, (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d))) Kcᶜ ≤ ENNReal.ofReal e := by
    intro e he
    have hpos : ∀ j : ℕ, 0 < e / 2 * (1 / 2 : ℝ) ^ j := fun j => by positivity
    choose R hR using fun j => htight (tm j) (e / 2 * (1 / 2 : ℝ) ^ j) (hpos j)
    refine ⟨Set.pi Set.univ (fun j => Metric.closedBall 0 (R j)),
      isCompact_univ_pi fun j => isCompact_closedBall _ _, fun n => ?_⟩
    have hsub : (Set.pi Set.univ (fun j => Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R j)))ᶜ
        ⊆ ⋃ j, {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right, not_forall, not_le] at hω
      simpa using hω
    have hsum : Summable (fun j : ℕ => e / 2 * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d))) _
        ≤ (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
            (⋃ j, {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖}) := measure_mono hsub
      _ ≤ ∑' j, (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
            {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖} := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (e / 2 * (1 / 2 : ℝ) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          change (P n).map (Φ n) _ ≤ _
          rw [Measure.map_apply (hΦ n) (measurableSet_lt measurable_const
            ((measurable_pi_apply j).norm))]
          exact hR j n (tm j) le_rfl
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hpos j).le) hsum, tsum_mul_left,
            tsum_geometric_two]
          congr 1; ring
  have hT : IsTightMeasureSet {((ρ : ProbabilityMeasure (ℕ → EuclideanSpace ℝ (Fin d))) :
      Measure (ℕ → EuclideanSpace ℝ (Fin d))) | ρ ∈ Set.range νs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεt : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => by rw [hεt]; exact le_top⟩
    obtain ⟨Kc, hKc, h⟩ := htightR ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨Kc, hKc, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (h n).trans (le_of_eq (ENNReal.ofReal_toReal hεt))
  obtain ⟨νL, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
      (fun n => subset_closure ⟨n, rfl⟩)
  set Q : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := (νL : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
    with hQ
  have hlimφ : Tendsto (fun n => νs (φ n)) atTop (𝓝 νL) := hlim
  -- (1) stochastic continuity of the limit coordinates
  have hQc : ∀ (N m i j : ℕ), tm i ≤ (N : ℝ≥0) → tm j ≤ (N : ℝ≥0) → dist (tm i) (tm j) ≤ δ0 N m →
      Q {ω | (1 / 2 : ℝ) ^ m < ‖ω j - ω i‖} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro N m i j hi hj hij
    have hG : IsOpen {ω : ℕ → EuclideanSpace ℝ (Fin d) | (1 / 2 : ℝ) ^ m < ‖ω j - ω i‖} :=
      isOpen_lt continuous_const ((continuous_apply j).sub (continuous_apply i)).norm
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlimφ hG).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    change (P (φ n)).map (Φ (φ n)) _ ≤ _
    rw [Measure.map_apply (hΦ _) hG.measurableSet]
    exact hδ0P N m (φ n) (tm i) (tm j) hi hj hij
  -- (2) a.s. convergence along the approximations
  have hconv : ∀ t, ∀ᵐ ω ∂Q, ∃ c, Tendsto (fun m => ω (κ t m)) atTop (𝓝 c) := by
    intro t
    set sm : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin d)) := fun m =>
      {ω | (1 / 2 : ℝ) ^ m < ‖ω (κ t (m + 1)) - ω (κ t m)‖}
    have hsm : ∀ m, Q (sm m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m =>
      hQc (hor t) m (κ t m) (κ t (m + 1)) (hκN t m) (hκN t (m + 1)) (hκdd t m (m + 1) (by omega))
    have hsum : ∑' m, Q (sm m) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsm)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have hcs : CauchySeq (fun m => ω (κ t (m + N))) := by
      refine cauchySeq_of_le_geometric_two (C := 2 * (1 / 2 : ℝ) ^ N) fun m => ?_
      have := hN (m + N) (by omega)
      simp only [sm, Set.mem_ofPred_eq, not_lt] at this
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      calc _ ≤ (1 / 2 : ℝ) ^ (m + N) := by
            have e : m + 1 + N = m + N + 1 := by ring
            rw [e]; exact this
        _ = 2 * (1 / 2 : ℝ) ^ N / 2 / 2 ^ m := by
            rw [pow_add]; field_simp
            rw [← mul_pow]; norm_num
    exact cauchySeq_tendsto_of_complete ((cauchySeq_shift N).mp hcs)
  -- (3) the limit process, jointly measurable
  have hκm : ∀ m, Measurable (fun t => κ t m) := by
    intro m
    have h1 : Measurable (fun p : ℕ × ℝ≥0 => gi (J p.1 m) p.2) :=
      measurable_from_prod_countable_right fun N => measurable_gi (J N m)
    exact h1.comp (measurable_hor.prodMk measurable_id)
  have hev : Measurable (fun p : ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) => p.2 p.1) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply k
  set g : ℕ → ℝ≥0 × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun m p => p.2 (κ p.1 m) with hg
  have hgm : ∀ m, Measurable (g m) := fun m =>
    hev.comp (((hκm m).comp measurable_fst).prodMk measurable_snd)
  set A : Set (ℝ≥0 × (ℕ → EuclideanSpace ℝ (Fin d))) :=
    {p | ∃ c, Tendsto (fun m => g m p) atTop (𝓝 c)} with hA
  have hAm : MeasurableSet A :=
    StronglyMeasurable.measurableSet_exists_tendsto (fun m => (hgm m).stronglyMeasurable)
  set Yf : ℝ≥0 × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p => if p ∈ A then limUnder atTop (fun m => g m p) else 0 with hYf
  have hYf_tend : ∀ p ∈ A, Tendsto (fun m => g m p) atTop (𝓝 (Yf p)) := by
    intro p hp
    simp only [hYf, if_pos hp]
    exact tendsto_nhds_limUnder hp
  have hYfm : Measurable Yf := by
    refine measurable_of_tendsto_metrizable' atTop (f := fun m p =>
      if p ∈ A then g m p else 0) (fun m => ?_) ?_
    · exact Measurable.ite hAm (hgm m) measurable_const
    · rw [tendsto_pi_nhds]
      intro p
      by_cases hp : p ∈ A
      · simp only [if_pos hp]; exact hYf_tend p hp
      · simp only [if_neg hp, hYf]; exact tendsto_const_nhds
  set Y : ℝ≥0 → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω => Yf (t, ω) with hY
  have hYm : ∀ t, Measurable (Y t) := fun t => hYfm.comp (measurable_const.prodMk measurable_id)
  have hYae : ∀ t, ∀ᵐ ω ∂Q, Tendsto (fun m => ω (κ t m)) atTop (𝓝 (Y t ω)) := by
    intro t
    filter_upwards [hconv t] with ω hω
    exact hYf_tend (t, ω) hω
  -- (4) approximation of `Y t` by the grid coordinates
  have hYapp : ∀ t m, Q {ω | (1 / 2 : ℝ) ^ m < ‖Y t ω - ω (κ t m)‖} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro t m
    set S : Set (ℕ → EuclideanSpace ℝ (Fin d)) := {ω | (1 / 2 : ℝ) ^ m < ‖Y t ω - ω (κ t m)‖}
    set SM : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin d)) :=
      fun M => {ω | (1 / 2 : ℝ) ^ m < ‖ω (κ t M) - ω (κ t m)‖}
    have hSm : MeasurableSet S :=
      measurableSet_lt measurable_const ((hYm t).sub (measurable_pi_apply (κ t m))).norm
    have hSMm : ∀ M, MeasurableSet (SM M) := fun M =>
      measurableSet_lt measurable_const
        ((measurable_pi_apply (κ t M)).sub (measurable_pi_apply (κ t m))).norm
    have hSM : ∀ M, m ≤ M → Q (SM M) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun M hM =>
      hQc (hor t) m (κ t m) (κ t M) (hκN t m) (hκN t M) (hκdd t m M hM)
    have hpt : ∀ᵐ ω ∂Q, S.indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω ≤
        liminf (fun M => (SM M).indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω) atTop := by
      filter_upwards [hYae t] with ω hω
      by_cases hωS : ω ∈ S
      · rw [Set.indicator_of_mem hωS]
        have hT : Tendsto (fun M => ‖ω (κ t M) - ω (κ t m)‖) atTop
            (𝓝 ‖Y t ω - ω (κ t m)‖) := (hω.sub tendsto_const_nhds).norm
        have hev : ∀ᶠ M in atTop, ω ∈ SM M := hT.eventually (lt_mem_nhds (show (1 / 2 : ℝ) ^ m < ‖Y t ω - ω (κ t m)‖ from hωS))
        have hev' : ∀ᶠ M in atTop, (SM M).indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω = 1 :=
          hev.mono fun M hM => by rw [Set.indicator_of_mem hM]; rfl
        rw [liminf_congr hev', liminf_const]; exact le_rfl
      · rw [Set.indicator_of_notMem hωS]; exact bot_le
    calc Q S = ∫⁻ ω, S.indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω ∂Q := (lintegral_indicator_one hSm).symm
      _ ≤ ∫⁻ ω, liminf (fun M => (SM M).indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω) atTop ∂Q :=
          lintegral_mono_ae hpt
      _ ≤ liminf (fun M => ∫⁻ ω, (SM M).indicator (1 : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω ∂Q) atTop :=
          lintegral_liminf_le' fun M => (measurable_one.indicator (hSMm M)).aemeasurable
      _ = liminf (fun M => Q (SM M)) atTop := by
          congr 1; funext M; exact lintegral_indicator_one (hSMm M)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
          liminf_le_of_frequently_le' (Eventually.frequently
            (eventually_atTop.2 ⟨m, fun M hM => hSM M hM⟩))
  refine ⟨φ, hφ, ℕ → EuclideanSpace ℝ (Fin d), inferInstance, Q, inferInstance, Y, hYfm, ?_⟩
  intro k t F
  have hψ : ∀ n, Measurable (fun w (i : Fin k) => X (φ n) (t i) w) :=
    fun n => measurable_pi_lambda _ fun i => hXt _ _
  have hψY : Measurable (fun ω (i : Fin k) => Y (t i) ω) :=
    measurable_pi_lambda _ fun i => hYm _
  let μn : ℕ → ProbabilityMeasure (Fin k → EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨(P (φ n)).map (fun w i => X (φ n) (t i) w), Measure.isProbabilityMeasure_map (hψ n).aemeasurable⟩
  let μY : ProbabilityMeasure (Fin k → EuclideanSpace ℝ (Fin d)) :=
    ⟨Q.map (fun ω i => Y (t i) ω), Measure.isProbabilityMeasure_map hψY.aemeasurable⟩
  have hmain : Tendsto μn atTop (𝓝 μY) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨C₀, hC⟩ ⟨L, hL⟩
    have hfc : Continuous f := hL.continuous
    have hC0 : 0 ≤ C₀ := le_trans dist_nonneg (hC 0 0)
    have e1 : ∀ n, ∫ x, f x ∂(μn n : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
        ∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n) := fun n =>
      integral_map (hψ n).aemeasurable hfc.aestronglyMeasurable
    have e2 : ∫ x, f x ∂(μY : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
        ∫ ω, f (fun i => Y (t i) ω) ∂Q :=
      integral_map hψY.aemeasurable hfc.aestronglyMeasurable
    simp_rw [e1, e2]
    rw [Metric.tendsto_atTop]
    intro η hη
    have hβlim : Tendsto (fun m : ℕ => ((L : ℝ) + C₀ * k) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ((L : ℝ) + C₀ * k)
      simpa using this
    obtain ⟨m, hm⟩ := (hβlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))).exists
    have hρ0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hbnd : (L : ℝ) * (1 / 2 : ℝ) ^ m + C₀ * (k * (1 / 2 : ℝ) ^ m) < η / 4 := by
      have : (L : ℝ) * (1 / 2 : ℝ) ^ m + C₀ * (k * (1 / 2 : ℝ) ^ m) =
          ((L : ℝ) + C₀ * k) * (1 / 2 : ℝ) ^ m := by ring
      rw [this]; exact hm
    -- the bounded continuous functional of grid coordinates
    let gF : (ℕ → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun ω => f (fun i => ω (κ (t i) m)), hfc.comp (continuous_pi fun i => continuous_apply _)⟩
      C₀ (fun x y => hC _ _)
    have hgF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimφ) gF
    -- (D1) replace times by grid times for the approximants
    have hD1 : ∀ n, |∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n) -
        ∫ w, f (fun i => X (φ n) (tm (κ (t i) m)) w) ∂P (φ n)| ≤
          L * (1 / 2 : ℝ) ^ m + C₀ * (k * (1 / 2 : ℝ) ^ m) := by
      intro n
      refine integral_lip_diff f hC hL _ _ (hψ n)
        (measurable_pi_lambda _ fun i => hXt _ _) hρ0 hρ0.le (fun i => ?_)
      exact hδ0P (hor (t i)) m (φ n) (tm (κ (t i) m)) (t i) (hκN _ _) (hhor _)
        (by rw [dist_comm]; exact hκd _ _)
    -- (D3) the same for the limit
    have hD3 : |∫ ω, f (fun i => Y (t i) ω) ∂Q - ∫ ω, f (fun i => ω (κ (t i) m)) ∂Q| ≤
        L * (1 / 2 : ℝ) ^ m + C₀ * (k * (1 / 2 : ℝ) ^ m) :=
      integral_lip_diff f hC hL _ _ hψY
        (measurable_pi_lambda _ fun i => measurable_pi_apply _) hρ0 hρ0.le (fun i => hYapp _ _)
    -- (D2) weak convergence at grid times
    have hD2 : Tendsto (fun n => ∫ w, f (fun i => X (φ n) (tm (κ (t i) m)) w) ∂P (φ n)) atTop
        (𝓝 (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)) := by
      have e3 : ∀ n, ∫ ω, gF ω ∂(νs (φ n) : Measure (ℕ → EuclideanSpace ℝ (Fin d))) =
          ∫ w, f (fun i => X (φ n) (tm (κ (t i) m)) w) ∂P (φ n) := fun n =>
        integral_map (hΦ _).aemeasurable gF.continuous.aestronglyMeasurable
      simp_rw [e3] at hgF
      exact hgF
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hD2) (η / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    have h1 := hD1 n
    rw [Real.dist_eq] at h2 ⊢
    have := abs_sub_le (∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n))
      (∫ w, f (fun i => X (φ n) (tm (κ (t i) m)) w) ∂P (φ n))
      (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)
    have := abs_sub_le (∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n))
      (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q) (∫ ω, f (fun i => Y (t i) ω) ∂Q)
    rw [abs_sub_comm (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)] at this
    linarith
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmain) F
  have e1 : ∀ n, ∫ x, F x ∂(μn n : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
      ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n) := fun n =>
    integral_map (hψ n).aemeasurable F.continuous.aestronglyMeasurable
  have e2 : ∫ x, F x ∂(μY : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
      ∫ ω, F (fun i => Y (t i) ω) ∂Q :=
    integral_map hψY.aemeasurable F.continuous.aestronglyMeasurable
  simp_rw [e1, e2] at this
  exact this

end EthierKurtz.EC

end

open MeasureTheory Filter
open scoped NNReal Topology ENNReal BoundedContinuousFunction

theorem solution {d : ℕ} (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (htight : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) :=
  EthierKurtz.EC.fdd_compactness Ωs P X hXm htight hcont
