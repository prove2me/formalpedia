-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.value_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:00.554686+00:00
-- url     : https://prove2.me/submissions/ca7b02a7-afe6-42b3-bd92-12aaa7ae2706

import Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace VBasic

variable {Ω : Type*} [MeasurableSpace Ω]

lemma B_meas (M : Model Ω) : Measurable (Function.uncurry M.B) :=
  measurable_uncurry_of_continuous_of_measurable M.continuous (fun s => (M.measurable s).measurable)

lemma stock_meas (M : Model Ω) (x : ℝ) {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω => M.stock x (σ ω) ω) := by
  unfold Model.stock
  have h1 : Measurable (fun ω => M.B (σ ω) ω) :=
    (B_meas M).comp (hσ.prodMk measurable_id)
  have h2 : Measurable (fun ω => ((σ ω : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp hσ
  fun_prop

lemma adm_meas (M : Model Ω) {t : ℝ} {τ : Ω → ℝ≥0} (h : M.Admissible t τ) : Measurable τ := by
  apply measurable_of_Iic
  intro s
  have := M.filtration.le s _ (h.1 s)
  convert this using 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
  exact_mod_cast Iff.rfl

lemma adm_opt (M : Model Ω) {t : ℝ} {τ : Ω → ℝ≥0} (h : M.Admissible t τ) :
    ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s} := by
  intro s
  have := h.1.measurableSet_lt s
  convert this using 1
  ext ω
  simp only [Set.mem_setOf_eq]
  exact_mod_cast Iff.rfl

lemma integrand_meas (M : Model Ω) (x : ℝ) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) := by
  have h1 := stock_meas M x hτ
  have h2 : Measurable (fun ω => ((τ ω : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp hτ
  unfold Model.payoff
  fun_prop

lemma stock_nonneg (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (s : ℝ≥0) (ω : Ω) : 0 ≤ M.stock x s ω := by
  unfold Model.stock; positivity

lemma integrand_bounds (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (τ : Ω → ℝ≥0) (ω : Ω) :
    0 ≤ Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ∧
    Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ≤ M.K := by
  have hK := M.K_pos
  have hs := stock_nonneg M hx (τ ω) ω
  have he : Real.exp (-M.r * τ ω) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := M.r_pos; have : (0:ℝ) ≤ τ ω := (τ ω).2; nlinarith
  have hp0 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
  have hpK : M.payoff (M.stock x (τ ω) ω) ≤ M.K := max_le (by linarith) hK.le
  refine ⟨mul_nonneg (Real.exp_pos _).le hp0, ?_⟩
  calc _ ≤ 1 * M.K := mul_le_mul he hpK hp0 zero_le_one
    _ = M.K := one_mul _

lemma integrable_integrand (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Integrable (fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) M.P := by
  have := M.probability
  refine Integrable.of_bound (integrand_meas M x hτ).aestronglyMeasurable M.K
    (Eventually.of_forall fun ω => ?_)
  have := integrand_bounds M hx τ ω
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

lemma reward_le_K (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (τ : Ω → ℝ≥0) : M.reward x τ ≤ M.K := by
  have := M.probability
  unfold Model.reward
  have := norm_integral_le_of_norm_le_const (μ := M.P)
    (f := fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) (C := M.K)
    (Eventually.of_forall fun ω => by
      have := integrand_bounds M hx τ ω
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this
  exact (le_abs_self _).trans this

lemma bdd (M : Model Ω) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    BddAbove {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward x τ} :=
  ⟨M.K, by rintro v ⟨τ, -, rfl⟩; exact reward_le_K M hx τ⟩

lemma zero_adm (M : Model Ω) (t : ℝ) : M.Admissible t (fun _ => 0) :=
  ⟨by simpa using isStoppingTime_const M.filtration (0 : ℝ≥0), fun _ => bot_le⟩

lemma reward_zero (M : Model Ω) (x : ℝ) : M.reward x (fun _ => 0) = M.payoff x := by
  have := M.probability
  unfold Model.reward
  have h0 := M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [integral_eq_const]
  filter_upwards [h0] with ω hω
  simp [Model.stock, hω]

lemma nonempty_set (M : Model Ω) (t x : ℝ) :
    {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward x τ}.Nonempty :=
  ⟨_, _, zero_adm M t, rfl⟩

lemma le_value (M : Model Ω) {t x : ℝ} (hx : 0 ≤ x) {τ : Ω → ℝ≥0} (h : M.Admissible t τ) :
    M.reward x τ ≤ M.value t x :=
  le_csSup (bdd M t hx) ⟨τ, h, rfl⟩

lemma value_le (M : Model Ω) {t x c : ℝ}
    (h : ∀ τ : Ω → ℝ≥0, M.Admissible t τ → M.reward x τ ≤ c) : M.value t x ≤ c :=
  csSup_le (nonempty_set M t x) (by rintro v ⟨τ, hτ, rfl⟩; exact h τ hτ)

lemma payoff_le_value (M : Model Ω) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    M.payoff x ≤ M.value t x := by
  rw [← reward_zero M x]; exact le_value M hx (zero_adm M t)

lemma value_le_K (M : Model Ω) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : M.value t x ≤ M.K :=
  value_le M (fun τ _ => reward_le_K M hx τ)

lemma value_of_ge (M : Model Ω) {t : ℝ} (ht : M.T ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    M.value t x = M.payoff x := by
  refine le_antisymm (value_le M fun τ hτ => ?_) (payoff_le_value M t hx)
  have : τ = fun _ => 0 := by
    funext ω; have := hτ.2 ω
    rw [show (M.T - t).toNNReal = 0 from Real.toNNReal_of_nonpos (by linarith)] at this
    exact le_antisymm this bot_le
  rw [this, reward_zero]

lemma value_antitone (M : Model Ω) {t t' : ℝ} (htt : t ≤ t') {x : ℝ} (hx : 0 ≤ x) :
    M.value t' x ≤ M.value t x :=
  value_le M fun τ hτ => le_value M hx ⟨hτ.1, fun ω => (hτ.2 ω).trans
    (Real.toNNReal_le_toNNReal (by linarith))⟩

lemma payoff_convex (K a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (K - (a * p + b * q)) 0 ≤ a * max (K - p) 0 + b * max (K - q) 0 := by
  have h1 : a * (K - p) ≤ a * max (K - p) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * (K - q) ≤ b * max (K - q) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  have h3 : 0 ≤ a * max (K - p) 0 := mul_nonneg ha (le_max_right _ _)
  have h4 : 0 ≤ b * max (K - q) 0 := mul_nonneg hb (le_max_right _ _)
  refine max_le ?_ (by linarith)
  have : K - (a * p + b * q) = a * (K - p) + b * (K - q) := by
    have : K = (a + b) * K := by rw [hab, one_mul]
    linarith [this]
  linarith

lemma value_convex (M : Model Ω) (t : ℝ) : ConvexOn ℝ (Set.Ioi 0) (M.value t) := by
  have := M.probability
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0:ℝ) ≤ x := le_of_lt hx
  have hy' : (0:ℝ) ≤ y := le_of_lt hy
  simp only [smul_eq_mul]
  apply value_le
  intro τ hτ
  have hm := adm_meas M hτ
  calc M.reward (a * x + b * y) τ
      ≤ ∫ ω, (a * (Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) +
          b * (Real.exp (-M.r * τ ω) * M.payoff (M.stock y (τ ω) ω))) ∂M.P := by
        unfold Model.reward
        apply integral_mono (integrable_integrand M (by positivity) hm)
          (((integrable_integrand M hx' hm).const_mul a).add
            ((integrable_integrand M hy' hm).const_mul b))
        intro ω
        simp only [Pi.add_apply]
        have he := (Real.exp_pos (-M.r * τ ω)).le
        have := payoff_convex M.K a b (M.stock x (τ ω) ω) (M.stock y (τ ω) ω) ha hb hab
        have hs : M.stock (a * x + b * y) (τ ω) ω = a * M.stock x (τ ω) ω + b * M.stock y (τ ω) ω := by
          unfold Model.stock; ring
        rw [hs]; unfold Model.payoff
        nlinarith [mul_le_mul_of_nonneg_left this he]
    _ = a * M.reward x τ + b * M.reward y τ := by
        unfold Model.reward
        rw [integral_add ((integrable_integrand M hx' hm).const_mul a)
          ((integrable_integrand M hy' hm).const_mul b), integral_const_mul, integral_const_mul]
    _ ≤ a * M.value t x + b * M.value t y := by
        gcongr
        · exact le_value M hx' hτ
        · exact le_value M hy' hτ

lemma exp_one_integral (M : Model Ω) {t : ℝ} {τ : Ω → ℝ≥0} (hτ : M.Admissible t τ) :
    Integrable (fun ω => Real.exp (-M.r * τ ω) * M.stock 1 (τ ω) ω) M.P ∧
    ∫ ω, Real.exp (-M.r * τ ω) * M.stock 1 (τ ω) ω ∂M.P = 1 := by
  have h := exp_sampling M 1 _ τ hτ.2 (adm_opt M hτ)
  refine ⟨?_, h⟩
  by_contra hni
  rw [integral_undef hni] at h; norm_num at h

lemma reward_sub_le (M : Model Ω) {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {τ : Ω → ℝ≥0}
    (hτ : M.Admissible t τ) : M.reward x τ ≤ M.reward y τ + |x - y| := by
  have hm := adm_meas M hτ
  obtain ⟨hi, h1⟩ := exp_one_integral M hτ
  have key : M.reward x τ - M.reward y τ ≤
      ∫ ω, |x - y| * (Real.exp (-M.r * τ ω) * M.stock 1 (τ ω) ω) ∂M.P := by
    unfold Model.reward
    rw [← integral_sub (integrable_integrand M hx hm) (integrable_integrand M hy hm)]
    apply integral_mono ((integrable_integrand M hx hm).sub (integrable_integrand M hy hm))
      (hi.const_mul _)
    intro ω
    simp only [Pi.sub_apply]
    have he := (Real.exp_pos (-M.r * τ ω)).le
    set E := Real.exp (M.sigma * M.B (τ ω) ω + (M.r - M.sigma ^ 2 / 2) * (τ ω : ℝ)) with hE
    have hEp : 0 < E := Real.exp_pos _
    have hsx : M.stock x (τ ω) ω = x * E := rfl
    have hsy : M.stock y (τ ω) ω = y * E := rfl
    have hs1 : M.stock 1 (τ ω) ω = 1 * E := rfl
    rw [hsx, hsy, hs1]
    have hp : M.payoff (x * E) - M.payoff (y * E) ≤ |x - y| * E := by
      unfold Model.payoff
      have : |x - y| * E = |x * E - y * E| := by
        rw [← sub_mul, abs_mul, abs_of_pos hEp]
      rw [this]
      have := abs_max_sub_max_le_abs (M.K - x * E) (M.K - y * E) 0
      have h2 : |(M.K - x * E) - (M.K - y * E)| = |x * E - y * E| := by
        rw [show (M.K - x * E) - (M.K - y * E) = -(x * E - y * E) by ring, abs_neg]
      linarith [le_abs_self (max (M.K - x * E) 0 - max (M.K - y * E) 0)]
    calc Real.exp (-M.r * τ ω) * M.payoff (x * E) - Real.exp (-M.r * τ ω) * M.payoff (y * E)
        = Real.exp (-M.r * τ ω) * (M.payoff (x * E) - M.payoff (y * E)) := by ring
      _ ≤ Real.exp (-M.r * τ ω) * (|x - y| * E) := mul_le_mul_of_nonneg_left hp he
      _ = |x - y| * (Real.exp (-M.r * τ ω) * (1 * E)) := by ring
  rw [integral_const_mul, h1, mul_one] at key
  linarith

lemma value_lip (M : Model Ω) (t : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |M.value t x - M.value t y| ≤ |x - y| := by
  have h1 : M.value t x ≤ M.value t y + |x - y| :=
    value_le M fun τ hτ => (reward_sub_le M hx hy hτ).trans (by linarith [le_value M hy hτ])
  have h2 : M.value t y ≤ M.value t x + |y - x| :=
    value_le M fun τ hτ => (reward_sub_le M hy hx hτ).trans (by linarith [le_value M hx hτ])
  rw [abs_sub_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

lemma integrand_cont (M : Model Ω) (x : ℝ) (ω : Ω) :
    Continuous (fun u : ℝ≥0 => Real.exp (-M.r * u) * M.payoff (M.stock x u ω)) := by
  have hB := M.continuous ω
  unfold Model.payoff Model.stock
  fun_prop

lemma value_cont_t (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) : Continuous (fun t => M.value t x) := by
  have := M.probability
  rw [continuous_iff_seqContinuous]
  intro t t0 ht
  set a : ℕ → ℝ := fun n => min (t n) t0 with ha_def
  set b : ℕ → ℝ := fun n => max (t n) t0 with hb_def
  have ha : Tendsto a atTop (𝓝 t0) := by
    have := ht.min (tendsto_const_nhds (x := t0)); simpa using this
  have hb : Tendsto b atTop (𝓝 t0) := by
    have := ht.max (tendsto_const_nhds (x := t0)); simpa using this
  have hex : ∀ n : ℕ, ∃ τ : Ω → ℝ≥0, M.Admissible (a n) τ ∧
      M.value (a n) x - 1 / ((n:ℝ) + 1) < M.reward x τ := by
    intro n
    have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨v, ⟨τ, hτ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (nonempty_set M (a n) x)
      (show M.value (a n) x - 1 / ((n:ℝ) + 1) < M.value (a n) x by linarith)
    exact ⟨τ, hτ, hv⟩
  choose τ hτ hτv using hex
  set c : ℕ → ℝ≥0 := fun n => (M.T - b n).toNNReal with hc_def
  set d : ℕ → ℝ≥0 := fun n => (M.T - a n).toNNReal with hd_def
  set F : ℝ≥0 → Ω → ℝ := fun u ω => Real.exp (-M.r * u) * M.payoff (M.stock x u ω) with hF
  set h : ℕ → Ω → ℝ := fun n ω => |F (max (τ n ω) (c n)) ω - F (c n) ω| with hh
  have hFb : ∀ u ω, 0 ≤ F u ω ∧ F u ω ≤ M.K := fun u ω =>
    integrand_bounds M hx (fun _ => u) ω
  have hint : ∀ n, Integrable (h n) M.P := fun n =>
    ((integrable_integrand M hx ((adm_meas M (hτ n)).max measurable_const)).sub
      (integrable_integrand M hx (measurable_const : Measurable (fun _ : Ω => c n)))).abs
  have hbound : ∀ n, M.value (a n) x - M.value (b n) x ≤ 1 / ((n:ℝ) + 1) + ∫ ω, h n ω ∂M.P := by
    intro n
    have hm := adm_meas M (hτ n)
    have hadm : M.Admissible (b n) (fun ω => min (τ n ω) (c n)) := by
      refine ⟨?_, fun ω => min_le_right _ _⟩
      have h1 := (hτ n).1.min_const (c n)
      have : (fun ω => ((min (τ n ω) (c n) : ℝ≥0) : WithTop ℝ≥0)) =
          fun ω => min ((τ n ω : WithTop ℝ≥0)) ((c n : ℝ≥0) : WithTop ℝ≥0) := by
        funext ω; exact WithTop.coe_min _ _
      rw [this]; exact h1
    have hm' : Measurable (fun ω => min (τ n ω) (c n)) := hm.min measurable_const
    have key : M.reward x (τ n) - M.reward x (fun ω => min (τ n ω) (c n)) ≤ ∫ ω, h n ω ∂M.P := by
      unfold Model.reward
      rw [← integral_sub (integrable_integrand M hx hm) (integrable_integrand M hx hm')]
      apply integral_mono ((integrable_integrand M hx hm).sub (integrable_integrand M hx hm'))
        (hint n)
      intro ω
      simp only [Pi.sub_apply, hh]
      rcases le_total (τ n ω) (c n) with hle | hle
      · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
      · rw [min_eq_right hle, max_eq_left hle]; exact le_abs_self _
    have := le_value M hx hadm
    linarith [hτv n]
  have hc0 : Tendsto c atTop (𝓝 (M.T - t0).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp (tendsto_const_nhds.sub hb)
  have hd0 : Tendsto d atTop (𝓝 (M.T - t0).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp (tendsto_const_nhds.sub ha)
  have hlim : Tendsto (fun n => ∫ ω, h n ω ∂M.P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := M.P) (F := h) (f := fun _ => (0:ℝ))
      (fun _ => M.K) (fun n => (hint n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := hFb (max (τ n ω) (c n)) ω
        have h2 := hFb (c n) ω
        rw [abs_le]; constructor <;> linarith)
      (Eventually.of_forall fun ω => by
        have hmax : Tendsto (fun n => max (τ n ω) (c n)) atTop (𝓝 (M.T - t0).toNNReal) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc0 hd0 (fun n => le_max_right _ _)
            (fun n => max_le ((hτ n).2 ω) ?_)
          exact Real.toNNReal_le_toNNReal (by simp only [ha_def, hb_def]; linarith [min_le_max (a := t n) (b := t0)])
        have hcont := (integrand_cont M x ω).tendsto ((M.T - t0).toNNReal)
        have := ((hcont.comp hmax).sub (hcont.comp hc0)).abs
        simp only [sub_self, abs_zero] at this
        exact this)
    simpa using this
  have hsum : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1) + ∫ ω, h n ω ∂M.P) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hlim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hsum
  rw [Real.dist_eq]
  simp only [Function.comp]
  have e1 := value_antitone M (min_le_left (t n) t0) hx
  have e2 := value_antitone M (min_le_right (t n) t0) hx
  have e3 := value_antitone M (le_max_left (t n) t0) hx
  have e4 := value_antitone M (le_max_right (t n) t0) hx
  have := hbound n
  simp only [ha_def, hb_def] at this
  rw [abs_le]; constructor <;> linarith

lemma value_pos (M : Model Ω) {t x : ℝ} (ht : t < M.T) (hx : 0 < x) : 0 < M.value t x := by
  have := M.probability
  set h : ℝ≥0 := (M.T - t).toNNReal with hh
  have hhp : (0:ℝ) < h := by simp only [hh, Real.coe_toNNReal _ (by linarith : 0 ≤ M.T - t)]; linarith
  have hadm : M.Admissible t (fun _ => h) :=
    ⟨by simpa using isStoppingTime_const M.filtration h, fun _ => le_rfl⟩
  refine lt_of_lt_of_le ?_ (le_value M hx.le hadm)
  unfold Model.reward
  set a := (Real.log (M.K / x) - (M.r - M.sigma ^ 2 / 2) * h) / M.sigma with ha
  rw [integral_pos_iff_support_of_nonneg (fun ω => (integrand_bounds M hx.le (fun _ => h) ω).1)
    (integrable_integrand M hx.le measurable_const)]
  have hsa : M.sigma * a = Real.log (M.K / x) - (M.r - M.sigma ^ 2 / 2) * h := by
    simp only [ha]; field_simp [M.sigma_pos.ne']
  have hsub : M.B h ⁻¹' Set.Iio a ⊆
      Function.support (fun ω => Real.exp (-M.r * ((fun _ : Ω => h) ω : ℝ)) *
        M.payoff (M.stock x ((fun _ : Ω => h) ω) ω)) := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_Iio] at hω
    rw [Function.mem_support]
    apply ne_of_gt
    apply mul_pos (Real.exp_pos _)
    unfold Model.payoff Model.stock
    apply lt_max_of_lt_left
    have h1 : M.sigma * M.B h ω + (M.r - M.sigma ^ 2 / 2) * h < Real.log (M.K / x) := by
      have := mul_lt_mul_of_pos_left hω M.sigma_pos
      linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (div_pos M.K_pos hx)] at h2
    have h3 := mul_lt_mul_of_pos_left h2 hx
    have h4 : x * (M.K / x) = M.K := by field_simp
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hlaw := M.brownian.toIsPreBrownianReal.hasLaw_eval h
  rw [← Measure.map_apply (M.measurable h).measurable measurableSet_Iio, hlaw.map_eq]
  apply pos_iff_ne_zero.mpr
  intro h0
  have hv : h ≠ 0 := by intro e; rw [e] at hhp; simp at hhp
  have := gaussianReal_absolutelyContinuous' 0 hv h0
  simp at this

lemma joint_cont (M : Model Ω) :
    ContinuousOn (fun p : ℝ × ℝ => M.value p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hx0 : 0 < p.2 := hp.2
  have hc := (value_cont_t M hx0.le).continuousAt (x := p.1)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (ε / 2) (by linarith)
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun {q} hq hd => ?_⟩
  have hq2 : 0 < q.2 := hq.2
  rw [Prod.dist_eq] at hd
  have h1 : dist q.1 p.1 < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
  have h2 : dist q.2 p.2 < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
  have h3 := hδ' h1
  have hl := value_lip M q.1 hq2.le hx0.le
  rw [Real.dist_eq] at h2 h3 ⊢
  calc |M.value q.1 q.2 - M.value p.1 p.2|
      ≤ |M.value q.1 q.2 - M.value q.1 p.2| + |M.value q.1 p.2 - M.value p.1 p.2| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

end VBasic

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    (∀ t x : ℝ, 0 < x → M.payoff x ≤ M.value t x) ∧
    (∀ t x : ℝ, 0 < x → M.value t x ≤ M.K) ∧
    (∀ t x : ℝ, M.T ≤ t → 0 < x → M.value t x = M.payoff x) ∧
    (∀ t t' x : ℝ, t ≤ t' → 0 < x → M.value t' x ≤ M.value t x) ∧
    (∀ t : ℝ, ConvexOn ℝ (Set.Ioi 0) (M.value t)) ∧
    (∀ t x y : ℝ, 0 < x → 0 < y → |M.value t x - M.value t y| ≤ |x - y|) ∧
    ContinuousOn (fun p : ℝ × ℝ => M.value p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) ∧
    (∀ t x : ℝ, t < M.T → 0 < x → 0 < M.value t x) :=
  ⟨fun t _ hx => VBasic.payoff_le_value M t hx.le, fun t _ hx => VBasic.value_le_K M t hx.le,
    fun _ _ ht hx => VBasic.value_of_ge M ht hx.le, fun _ _ _ htt hx => VBasic.value_antitone M htt hx.le,
    VBasic.value_convex M, fun t _ _ hx hy => VBasic.value_lip M t hx.le hy.le, VBasic.joint_cont M,
    fun _ _ ht hx => VBasic.value_pos M ht hx⟩
