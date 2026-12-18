-- Prove2me | solution 1 for MultiunitProphetEVT.proposition_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:48.896472+00:00
-- url     : https://prove2.me/submissions/38a9f4c9-083c-483a-96b4-9aff17c4cf35

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
import Theorems.hex_24.hex_df.Thm_MultiunitProphetEVT_lemma_6_2
import Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
import Theorems.hex_08.hex_b3.Thm_MultiunitProphetEVT_weibull_endpoint_regVar
import Theorems.hex_99.hex_bf.Thm_MultiunitProphetEVT_weibull_tail_integral
import Theorems.hex_f1.hex_bf.Thm_MultiunitProphetEVT_weibull_dp_normalization

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics


private lemma real_Iio_eq_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x) = Function.leftLim (cdf μ) x := by
  have hnn : 0 ≤ Function.leftLim (cdf μ) x :=
    le_trans (cdf_nonneg μ (x - 1)) ((cdf μ).mono.le_leftLim (by linarith))
  rw [Measure.real]
  conv_lhs => rw [← measure_cdf μ]
  rw [(cdf μ).measure_Iio (tendsto_cdf_atBot μ), sub_zero, ENNReal.toReal_ofReal hnn]


/-- `P(X ≥ U(t)) ≥ 1/t` for `t > 1`. -/
private lemma tail_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t) :
    1 / t ≤ μ.real (Ici (U μ t)) := by
  have ht0 : 0 < t := by linarith
  set p := 1 - 1 / t with hp
  have hp0 : 0 < p := by rw [hp, sub_pos, div_lt_one ht0]; exact ht
  -- for v < U t, F v < p
  have hlt : ∀ v, v < U μ t → cdf μ v < p := by
    intro v hv
    by_contra hc
    push Not at hc
    -- p ≤ F v ⇒ U t ≤ v
    have hbdd : BddBelow {w : ℝ | p ≤ cdf μ w} := by
      obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
      refine ⟨w, fun s hs => ?_⟩
      by_contra h
      push Not at h
      have := (cdf μ).mono h.le
      simp only [mem_ofPred_eq] at hs
      linarith
    have : U μ t ≤ v := csInf_le hbdd hc
    linarith
  -- μ (Iio (U t)) ≤ p
  have hIio : μ.real (Iio (U μ t)) ≤ p := by
    have hlim : Tendsto (fun v => cdf μ v) (nhdsWithin (U μ t) (Iio (U μ t)))
        (nhds (μ.real (Iio (U μ t)))) := by
      rw [real_Iio_eq_leftLim]; exact (cdf μ).mono.tendsto_leftLim (U μ t)
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun v hv => (hlt v hv).le)
  have hsum : μ.real (Iio (U μ t)) + μ.real (Ici (U μ t)) = 1 := by
    rw [← measureReal_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici, Iio_union_Ici,
      probReal_univ]
  linarith


private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)


/-- Tail-integral identity `E[(X - c)⁺] = ∫_c^∞ F̄`. -/
private lemma posPart_integral_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (x - c) 0 ∂μ = ∫ u in Ioi c, tailF μ u := by
  have hint : Integrable (fun x : ℝ => max (x - c) 0) μ :=
    (hmean.sub (integrable_const c)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  have hset : ∀ t : ℝ, 0 < t → {a : ℝ | t < max (a - c) 0} = Ioi (t + c) := by
    intro t ht
    ext a
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h
      rcases le_total (a - c) 0 with h' | h'
      · rw [max_eq_right h'] at h; linarith
      · rw [max_eq_left h'] at h; linarith
    · intro h
      rw [max_eq_left (by linarith)]; linarith
  have h1 : ∫ t in Ioi (0 : ℝ), μ.real {a : ℝ | t < max (a - c) 0} =
      ∫ t in Ioi (0 : ℝ), tailF μ (t + c) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [hset t ht, tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  rw [h1]
  have h2 := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) (fun u => tailF μ u) (Ioi c)
  have h3 : (fun x : ℝ => x + c) ⁻¹' Ioi c = Ioi 0 := by
    ext x; simp
  rw [h3] at h2
  exact h2


private lemma dp_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) :
    ∀ t j : ℕ, 0 ≤ dpVal μ t j ∧ dpVal μ t j ≤ dpVal μ t (j + 1) := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  have hI : ∀ τ : ℝ, ∫ x in Ici τ, x ∂μ ≤ ∫ x, x ∂μ := fun τ => setIntegral_le_integral hmean hae
  have hI0 : ∀ τ : ℝ, 0 ≤ ∫ x in Ici τ, x ∂μ :=
    fun τ => integral_nonneg_of_ae (ae_restrict_of_ae hae)
  intro t
  induction t with
  | zero => intro j; simp [dpVal]
  | succ t ih =>
    have hbdd : ∀ j, BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
      intro j
      refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
      rintro _ ⟨τ, rfl⟩
      have h1 := hI τ
      have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      simp only
      nlinarith
    have hpos : ∀ j, 0 ≤ dpVal μ (t + 1) (j + 1) := by
      intro j
      simp only [dpVal]
      refine le_trans ?_ (le_ciSup (hbdd j) ⟨0, Set.mem_Ici.mpr le_rfl⟩)
      have := hI0 0
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (0 : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (0 : ℝ))
      simp only
      positivity
    intro j
    cases j with
    | zero =>
      refine ⟨by simp [dpVal], ?_⟩
      have := hpos 0
      simpa [dpVal] using this
    | succ j =>
      refine ⟨hpos j, ?_⟩
      simp only [dpVal]
      refine ciSup_mono (hbdd (j + 1)) (fun τ => ?_)
      have h1 := (ih j).2
      have h2 := (ih (j + 1)).2
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (τ : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      nlinarith

private lemma dp_zero (μ : Measure ℝ) (n : ℕ) : dpVal μ n 0 = 0 := by
  cases n <;> simp [dpVal]


private lemma ae_nonneg_of (μ : Measure ℝ) (hμ : μ (Iio 0) = 0) : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hμ

private lemma real_Iio_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    μ.real (Iio τ) = 1 - μ.real (Ici τ) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]

/-- Boundedness of the family maximized in the DP recursion. -/
private lemma dp_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (t j : ℕ) :
    BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
  have hae := ae_nonneg_of μ hμ
  refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
  rintro _ ⟨τ, rfl⟩
  have h1 : ∫ x in Ici (τ : ℝ), x ∂μ ≤ ∫ x, x ∂μ := setIntegral_le_integral hmean hae
  have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
  have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
  have h4 := (dp_facts μ hμ hmean t j).1
  have h5 := (dp_facts μ hμ hmean t (j + 1)).1
  simp only
  nlinarith

/-- More arrivals cannot hurt: `V(t, j) ≤ V(t+1, j)`. -/
private lemma dp_mono_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (t j : ℕ) : dpVal μ t j ≤ dpVal μ (t + 1) j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; rw [dp_zero, dp_zero]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have := (dp_facts μ hμ hmean 1 j).1
    simpa [dpVal] using this
  have h := lemma_6_2 μ hμ hmean (t + 1) j (by omega) hj
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  have : 0 ≤ ∫ u in Ioi (dpVal μ t j - dpVal μ t (j - 1)), tailF μ u :=
    setIntegral_nonneg measurableSet_Ioi (fun u _ => by
      unfold tailF; linarith [cdf_le_one μ u])
  linarith

private lemma dp_mono_t (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (j : ℕ) {a b : ℕ} (hab : a ≤ b) :
    dpVal μ a j ≤ dpVal μ b j := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact le_trans ih (dp_mono_succ μ hμ hmean b j)

/-- Splitting the horizon: `V(a, 1) + V(b, j) ≤ V(a + b, j + 1)`. -/
private lemma dp_super (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (b j : ℕ) :
    ∀ a : ℕ, dpVal μ a 1 + dpVal μ b j ≤ dpVal μ (a + b) (j + 1) := by
  intro a
  induction a with
  | zero =>
    simp only [zero_add]
    have := (dp_facts μ hμ hmean b j).2
    have h0 : dpVal μ 0 1 = 0 := by simp [dpVal]
    linarith
  | succ a ih =>
    haveI : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
    rw [show a + 1 + b = (a + b) + 1 by ring]
    have hmono := dp_mono_t μ hμ hmean j (show b ≤ a + b by omega)
    have hbdd := dp_bdd μ hμ hmean (a + b) j
    have key : dpVal μ (a + 1) 1 ≤ dpVal μ (a + b + 1) (j + 1) - dpVal μ b j := by
      simp only [dpVal]
      refine ciSup_le (fun τ => ?_)
      rw [le_sub_iff_add_le]
      refine le_trans ?_ (le_ciSup hbdd τ)
      have hP := real_Iio_eq μ (τ : ℝ)
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (τ : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      have e1 : dpVal μ b j * μ.real (Ici (τ : ℝ)) ≤ dpVal μ (a + b) j * μ.real (Ici (τ : ℝ)) :=
        mul_le_mul_of_nonneg_right hmono h6
      have e2 : (dpVal μ a 1 + dpVal μ b j) * μ.real (Iio (τ : ℝ)) ≤
          dpVal μ (a + b) (j + 1) * μ.real (Iio (τ : ℝ)) := mul_le_mul_of_nonneg_right ih h7
      have h0 : dpVal μ a 0 = 0 := dp_zero μ a
      simp only [h0, zero_mul, add_zero, zero_add]
      have e3 : dpVal μ b j * μ.real (Iio (τ : ℝ)) = dpVal μ b j * (1 - μ.real (Ici (τ : ℝ))) := by
        rw [hP]
      linarith
    linarith

/-- Single unit with a fixed threshold `u ≥ 0`: `V(m, 1) ≥ u (1 - (1-p)^m)`, `p = P(X ≥ u)`. -/
private lemma dp_single (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ m : ℕ, u * (1 - (1 - μ.real (Ici u)) ^ m) ≤ dpVal μ m 1 := by
  intro m
  induction m with
  | zero => simp [dpVal]
  | succ m ih =>
    have hbdd := dp_bdd μ hμ hmean m 0
    simp only [dpVal]
    refine le_trans ?_ (le_ciSup hbdd ⟨u, Set.mem_Ici.mpr hu⟩)
    simp only
    have hP := real_Iio_eq μ u
    have hp0 := measureReal_nonneg (μ := μ) (s := Ici u)
    have hp1 : μ.real (Ici u) ≤ 1 := measureReal_le_one
    have hint : u * μ.real (Ici u) ≤ ∫ x in Ici u, x ∂μ := by
      have := setIntegral_ge_of_const_le (s := Ici u) (c := u) (f := fun x : ℝ => x) (μ := μ)
        measurableSet_Ici (measure_ne_top μ _) (fun x hx => hx) hmean.integrableOn
      rw [smul_eq_mul] at this
      linarith
    have h0 : dpVal μ m 0 = 0 := dp_zero μ m
    rw [h0, zero_mul, add_zero, hP]
    have hq : 0 ≤ 1 - μ.real (Ici u) := by linarith
    have e : u * (1 - (1 - μ.real (Ici u)) ^ (m + 1)) =
        u * μ.real (Ici u) + u * (1 - (1 - μ.real (Ici u)) ^ m) * (1 - μ.real (Ici u)) := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right ih hq]

/-- `E[(X-τ)⁺] ≤ E[(X-s)⁺] + (s-τ)⁺`. -/
private lemma tail_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (τ s : ℝ) :
    (∫ u in Ioi τ, tailF μ u) ≤ (∫ u in Ioi s, tailF μ u) + max (s - τ) 0 := by
  rw [← posPart_integral_eq_tail μ hmean τ, ← posPart_integral_eq_tail μ hmean s]
  have h1 : Integrable (fun x : ℝ => max (x - s) 0) μ := (hmean.sub (integrable_const s)).pos_part
  have h2 : Integrable (fun x : ℝ => max (x - τ) 0) μ := (hmean.sub (integrable_const τ)).pos_part
  have : ∫ x, max (x - s) 0 + max (s - τ) 0 ∂μ = (∫ x, max (x - s) 0 ∂μ) + max (s - τ) 0 := by
    rw [integral_add h1 (integrable_const _)]; simp
  rw [← this]
  refine integral_mono h2 (h1.add (integrable_const _)) (fun x => ?_)
  simp only
  rcases le_total (x - τ) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    have := le_max_left (x - s) 0
    have := le_max_left (s - τ) 0
    linarith

/-- The Lagrangian (prophet-type) upper bound `V^dp(n,k) ≤ k s + n E[(X-s)⁺]` for `s ≥ 0`. -/
private lemma dp_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ n k : ℕ, dpVal μ n k ≤ k * s + n * ∫ u in Ioi s, tailF μ u := by
  have hae := ae_nonneg_of μ hμ
  have hR : 0 ≤ ∫ u in Ioi s, tailF μ u := setIntegral_nonneg measurableSet_Ioi (fun u _ => by
    unfold tailF; linarith [cdf_le_one μ u])
  have hEX : (∫ x, x ∂μ) ≤ (∫ u in Ioi s, tailF μ u) + s := by
    have h := tail_shift μ hmean 0 s
    rw [← posPart_integral_eq_tail μ hmean 0] at h
    have : (∫ x, max (x - 0) 0 ∂μ) = ∫ x, x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp [hx]
    rw [this, sub_zero, max_eq_left hs] at h
    exact h
  intro n
  induction n with
  | zero => intro k; simp [dpVal]; positivity
  | succ n ih =>
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [dp_zero]; positivity
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      haveI : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
      simp only [dpVal]
      refine ciSup_le (fun τ => ?_)
      have h1 : ∫ x in Ici (τ : ℝ), x ∂μ ≤ ∫ x, x ∂μ := setIntegral_le_integral hmean hae
      have h0 : ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
      push_cast
      have : (0 : ℝ) ≤ j * s := by positivity
      simp only [zero_mul, add_zero]
      nlinarith
    have h := lemma_6_2 μ hμ hmean (n + 1) k (by omega) hk
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    have h1 := ih k
    have h2 := ih (k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h2
    have h3 := tail_shift μ hmean (dpVal μ n k - dpVal μ n (k - 1)) s
    push_cast
    rcases le_total (s - (dpVal μ n k - dpVal μ n (k - 1))) 0 with hm | hm
    · rw [max_eq_right hm] at h3; nlinarith
    · rw [max_eq_left hm] at h3; nlinarith

/-- The CE threshold is nonnegative for a law on `ℝ₊`. -/
private lemma quantile_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ ResAllocGaps.quantile μ p := by
  by_contra h
  push Not at h
  have := (quantile_le_iff μ hp0 hp1 (ResAllocGaps.quantile μ p)).mp le_rfl
  have hc : cdf μ (ResAllocGaps.quantile μ p) ≤ 0 := by
    rw [cdf_eq_real]
    have : μ (Iic (ResAllocGaps.quantile μ p)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr h) hμ
    simp [Measure.real, this]
  linarith

/-- The CE heuristic is a feasible policy: `V^ce ≤ V^dp`. -/
private lemma ce_le_dp (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) : ∀ n k : ℕ, ceVal μ n k ≤ dpVal μ n k := by
  intro n
  induction n with
  | zero => intro k; simp [ceVal, dpVal]
  | succ t ih =>
    intro k
    cases k with
    | zero => simp [ceVal, dpVal]
    | succ j =>
      have hbdd := dp_bdd μ hμ hmean t j
      rw [ceVal, dpVal]
      split_ifs with hlt
      · set q := ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) with hq
        have hp0 : 0 < 1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
          have : ((j + 1 : ℕ) : ℝ) < ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [sub_pos, div_lt_one (by positivity)]; exact this
        have hp1 : 1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) < 1 := by
          have : 0 < ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hq0 : 0 ≤ q := quantile_nonneg μ hμ hp0 hp1
        refine le_trans ?_ (le_ciSup hbdd ⟨q, Set.mem_Ici.mpr hq0⟩)
        simp only
        have h6 := measureReal_nonneg (μ := μ) (s := Ici q)
        have h7 := measureReal_nonneg (μ := μ) (s := Iio q)
        nlinarith [mul_le_mul_of_nonneg_right (ih j) h6, mul_le_mul_of_nonneg_right (ih (j + 1)) h7]
      · refine le_trans ?_ (le_ciSup hbdd ⟨0, Set.mem_Ici.mpr le_rfl⟩)
        simp only
        have hI : ∫ x in Ici (0 : ℝ), x ∂μ = ∫ x, x ∂μ := by
          refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
          have : ∀ᵐ x ∂μ, x ∉ (Ici (0 : ℝ))ᶜ := by
            filter_upwards [ae_nonneg_of μ hμ] with x hx
            simp [hx]
          filter_upwards [this] with x hx h
          exact absurd h hx
        have hP1 : μ.real (Ici (0 : ℝ)) = 1 := by
          have := real_Iio_eq μ 0
          have h0 : μ.real (Iio (0 : ℝ)) = 0 := by simp [Measure.real, hμ]
          linarith
        have h0 : μ.real (Iio (0 : ℝ)) = 0 := by simp [Measure.real, hμ]
        rw [hI, hP1, h0, mul_one, mul_zero, add_zero]
        linarith [ih j]
private lemma ceVal_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ n k : ℕ, 0 ≤ ceVal μ n k := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  intro n
  induction n with
  | zero => intro k; simp [ceVal]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [ceVal]
    | succ j =>
      rw [ceVal]
      split_ifs
      · have h1 := integral_nonneg_of_ae (ae_restrict_of_ae hae
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))))
        have h2 := ih j
        have h3 := ih (j + 1)
        have h4 := measureReal_nonneg (μ := μ)
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have h5 := measureReal_nonneg (μ := μ)
          (s := Iio (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have := mul_nonneg h2 h4
        have := mul_nonneg h3 h5
        linarith
      · have h1 := integral_nonneg_of_ae hae
        have h2 := ih j
        linarith

private lemma ceVal_zero (μ : Measure ℝ) (n : ℕ) : ceVal μ n 0 = 0 := by
  cases n <;> simp [ceVal]

/-- CE lower bound: with `u = F←(1 - k/(m+1))`, `V^ce(m+i, j) ≥ u j i/(m+i)` for `j ≤ k ≤ m`
(each acceptance after time `m` is worth at least `u`; acceptance times form a uniform subset). -/
private lemma ce_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∀ i j : ℕ, j ≤ k → ResAllocGaps.quantile μ (1 - (k : ℝ) / ((m : ℝ) + 1)) * j * i /
      ((m : ℝ) + i) ≤ ceVal μ (m + i) j := by
  set u := ResAllocGaps.quantile μ (1 - (k : ℝ) / ((m : ℝ) + 1)) with hu
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hk hkm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hp0 : 0 < 1 - (k : ℝ) / ((m : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hp1 : 1 - (k : ℝ) / ((m : ℝ) + 1) < 1 := by
    have : 0 < (k : ℝ) / ((m : ℝ) + 1) := by positivity
    linarith
  have hu0 : 0 ≤ u := quantile_nonneg μ hμ hp0 hp1
  intro i
  induction i with
  | zero =>
    intro j hj
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact ceVal_nonneg μ hμ m j
  | succ i ih =>
    intro j hj
    cases j with
    | zero => simp [ceVal_zero]
    | succ j' =>
      have hlt : j' + 1 < m + (i + 1) := by omega
      have h66 := lemma_6_6 μ hμ hcont hmean (m + (i + 1)) (j' + 1) (by omega) (by omega)
        hlt.le
      simp only [if_pos hlt] at h66
      rw [show m + (i + 1) - 1 = m + i by omega, Nat.add_sub_cancel] at h66
      push_cast at h66 ⊢
      set T : ℝ := (m : ℝ) + i with hT
      have hT1 : (1 : ℝ) ≤ T := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
                                   linarith
      have hTe : (m : ℝ) + ((i : ℝ) + 1) = T + 1 := by rw [hT]; ring
      rw [hTe] at h66 ⊢
      set J : ℝ := (j' : ℝ) + 1 with hJ
      have hJk : J ≤ k := by rw [hJ]; exact_mod_cast hj
      have hJT : J ≤ T + 1 := by
        have : (J : ℝ) ≤ m := le_trans hJk hkm'
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      set q := ResAllocGaps.quantile μ (1 - J / (T + 1)) with hq
      have hqp0 : 0 < 1 - (k : ℝ) / ((m : ℝ) + 1) := hp0
      have hqp1 : 1 - J / (T + 1) < 1 := by
        have : 0 < J / (T + 1) := by positivity
        linarith
      have huq : u ≤ q := by
        refine quantile_mono μ hp0 hqp1 ?_
        have : J / (T + 1) ≤ (k : ℝ) / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith
        linarith
      have hI : 0 ≤ ∫ u in Ioi q, tailF μ u := setIntegral_nonneg measurableSet_Ioi (fun u _ => by
        unfold tailF; linarith [cdf_le_one μ u])
      have hA := ih j' (by omega)
      have hB := ih (j' + 1) hj
      push_cast at hA hB
      rw [← hJ] at hB
      have hc1 : 0 ≤ J / (T + 1) := by positivity
      have hc2 : 0 ≤ 1 - J / (T + 1) := by rw [sub_nonneg, div_le_one (by positivity)]; exact hJT
      have e1 := mul_le_mul_of_nonneg_left hA hc1
      have e2 := mul_le_mul_of_nonneg_left hB hc2
      have e3 : u * (J / (T + 1)) ≤ q * (J / (T + 1)) := mul_le_mul_of_nonneg_right huq hc1
      have hL : J / (T + 1) * (u * j' * i / T) + u * (J / (T + 1)) +
          (1 - J / (T + 1)) * (u * J * i / T) = u * J * (i + 1) / (T + 1) := by
        rw [hJ, hT]; field_simp; ring
      rw [h66]
      linarith

private lemma harm_succ (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1)) =
      (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) + 1 / ((n : ℝ) + 1) :=
  Finset.sum_range_succ _ _

/-- Drift lemma: if the increments tend to zero and, for every small `ε`, the sequence is pushed
up by at least `η/n` when it is below `g - ε` and pushed down by at least `η/n` when it is above
`g + ε`, then it converges to `g`. -/
private lemma drift_tendsto (x : ℕ → ℝ) (g ε0 : ℝ) (hε0 : 0 < ε0)
    (hinc : Tendsto (fun n : ℕ => x n - x (n - 1)) atTop (nhds 0))
    (hup : ∀ ε, 0 < ε → ε < ε0 → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      g + ε ≤ x (n - 1) → x n - x (n - 1) ≤ -(η / n))
    (hlo : ∀ ε, 0 < ε → ε < ε0 → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      x (n - 1) ≤ g - ε → η / n ≤ x n - x (n - 1)) :
    Tendsto x atTop (nhds g) := by
  have hH : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min (ε / 3) (ε0 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have heε : e ≤ ε / 3 := min_le_left _ _
  have heε0 : e < ε0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨η1, hη1, hU⟩ := hup e he0 heε0
  obtain ⟨η2, hη2, hL⟩ := hlo e he0 heε0
  have hI : ∀ᶠ n : ℕ in atTop, |x n - x (n - 1)| < e := by
    have := hinc.eventually (Metric.ball_mem_nhds 0 he0)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.and (hL.and (hI.and (eventually_ge_atTop 1))))
  have hHN : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := by
    refine (hH.comp (tendsto_add_atTop_nat N)).congr (fun m => ?_)
    simp only [Function.comp, add_comm]
  -- the sequence gets above `g - e` at some time `m ≥ N`
  have hreachL : ∃ m, N ≤ m ∧ g - e < x m := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ m : ℕ, x N + η2 * ((∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) ≤ x (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨-, hl, -, hn1⟩ := hN (N + m + 1) (by omega)
        have hsub : N + m + 1 - 1 = N + m := by omega
        rw [hsub] at hl
        have := hl (hcon (N + m) (by omega))
        rw [show N + (m + 1) = N + m + 1 by ring, harm_succ]
        have hc : ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hc] at this
        have : η2 * (1 / (((N + m : ℕ) : ℝ) + 1)) = η2 / (((N + m : ℕ) : ℝ) + 1) := by ring
        nlinarith
    obtain ⟨m, hm⟩ := hHN.eventually
      (eventually_gt_atTop ((∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) +
        (g - x N) / η2)) |>.exists
    have h1 := hgrow m
    have h2 := hcon (N + m) (by omega)
    have : (g - x N) / η2 * η2 = g - x N := div_mul_cancel₀ _ hη2.ne'
    nlinarith
  have hreachU : ∃ m, N ≤ m ∧ x m < g + e := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ m : ℕ, x (N + m) ≤ x N - η1 * ((∑ i ∈ Finset.range (N + m),
        (1 : ℝ) / ((i : ℝ) + 1)) - ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨hu, -, -, hn1⟩ := hN (N + m + 1) (by omega)
        have hsub : N + m + 1 - 1 = N + m := by omega
        rw [hsub] at hu
        have := hu (hcon (N + m) (by omega))
        rw [show N + (m + 1) = N + m + 1 by ring, harm_succ]
        have hc : ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hc] at this
        have : η1 * (1 / (((N + m : ℕ) : ℝ) + 1)) = η1 / (((N + m : ℕ) : ℝ) + 1) := by ring
        nlinarith
    obtain ⟨m, hm⟩ := hHN.eventually
      (eventually_gt_atTop ((∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) +
        (x N - g) / η1)) |>.exists
    have h1 := hgrow m
    have h2 := hcon (N + m) (by omega)
    have : (x N - g) / η1 * η1 = x N - g := div_mul_cancel₀ _ hη1.ne'
    nlinarith
  obtain ⟨m1, hm1N, hm1⟩ := hreachL
  obtain ⟨m2, hm2N, hm2⟩ := hreachU
  have hstayL : ∀ n, m1 ≤ n → g - 2 * e < x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      obtain ⟨-, hl, hi, -⟩ := hN (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub] at hl hi
      by_cases h : x n ≤ g - e
      · have := hl h
        have : 0 < η2 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      · push Not at h
        have := (abs_lt.mp hi).1
        linarith
  have hstayU : ∀ n, m2 ≤ n → x n < g + 2 * e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      obtain ⟨hu, -, hi, -⟩ := hN (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub] at hu hi
      by_cases h : g + e ≤ x n
      · have := hu h
        have : 0 < η1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      · push Not at h
        have := (abs_lt.mp hi).2
        linarith
  refine ⟨max m1 m2, fun n hn => ?_⟩
  have h1 := hstayL n (le_trans (le_max_left _ _) hn)
  have h2 := hstayU n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A nonnegative sequence that never increases above `M` and gains at most `1` per step below
`M` is bounded. -/
private lemma bdd_of_cap (x : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (M : ℝ)
    (hstep : ∀ᶠ n : ℕ in atTop, (M ≤ x (n - 1) → x n ≤ x (n - 1)) ∧ (x (n - 1) < M → x n ≤ M + 1)) :
    ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and (eventually_ge_atTop 1))
  set B := max (x N) (M + 1)
  have hclaim : ∀ m : ℕ, x (N + m) ≤ B := by
    intro m
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      obtain ⟨⟨h1, h2⟩, -⟩ := hN (N + (m + 1)) (by omega)
      have hsub : N + (m + 1) - 1 = N + m := by omega
      rw [hsub] at h1 h2
      by_cases h : M ≤ x (N + m)
      · exact le_trans (h1 h) ih
      · push Not at h
        exact le_trans (h2 h) (le_max_right _ _)
  refine ⟨B + ∑ i ∈ Finset.range N, x i, fun n => ?_⟩
  rw [abs_of_nonneg (hx0 n)]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg (fun i _ => hx0 i)
  have hB0 : 0 ≤ B := le_trans (hx0 N) (le_max_left _ _)
  rcases lt_or_ge n N with h | h
  · have := Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.mpr h)
    linarith
  · have := hclaim (n - N)
    rw [Nat.add_sub_cancel' h] at this
    linarith

private noncomputable def gS (γ : ℝ) (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else v j / (1 - γ) ^ γ

private lemma g_facts (γ : ℝ) (hγ0 : γ ≠ 0) (hγ1 : γ < 1) (v : ℕ → ℝ) (hv : IsVSeq γ v)
    (j : ℕ) (hj : 1 ≤ j) :
    gS γ v (j - 1) < gS γ v j ∧
      γ * gS γ v j = γ / (1 - γ) * (gS γ v j - gS γ v (j - 1)) ^ (-((1 - γ) / γ)) := by
  set A := 1 - γ with hA
  have hA0 : 0 < A := by rw [hA]; linarith
  have hAg : A ^ (-γ) = (A ^ γ)⁻¹ := Real.rpow_neg hA0.le γ
  have hAexp : (A ^ (-γ)) ^ (-((1 - γ) / γ)) = A ^ (1 - γ) := by
    rw [← Real.rpow_mul hA0.le]; congr 1; field_simp
  have hA1 : A ^ (1 - γ) = A * A ^ (-γ) := by
    rw [show (1 : ℝ) - γ = 1 + -γ by ring, Real.rpow_add hA0, Real.rpow_one]
  have hAγ : 0 < A ^ γ := Real.rpow_pos_of_pos hA0 γ
  rcases Nat.lt_or_ge j 2 with h | h
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [gS, Nat.sub_self, if_true, one_ne_zero, if_false, hv.1, sub_zero]
    refine ⟨by positivity, ?_⟩
    rw [one_div, ← hAg, hAexp, hA1]
    field_simp
  · obtain ⟨hz, hiff⟩ := hv.2 j h
    set z := v j - v (j - 1) with hzdef
    have hroot := (hiff z hz).mpr rfl
    have hj0 : j ≠ 0 := by omega
    have hj10 : j - 1 ≠ 0 := by omega
    simp only [gS, hj0, hj10, if_false]
    refine ⟨by rw [div_lt_div_iff_of_pos_right hAγ]; linarith, ?_⟩
    have hsplit : z ^ (1 / γ) = z * z ^ (1 / γ - 1) := by
      rw [show (1 : ℝ) / γ = 1 + (1 / γ - 1) by ring, Real.rpow_add hz, Real.rpow_one]
      ring_nf
    have hβ : (1 : ℝ) / γ - 1 = (1 - γ) / γ := by field_simp
    have hvk : v j * z ^ ((1 - γ) / γ) = 1 := by
      rw [← hβ]
      have : v j = z + v (j - 1) := by rw [hzdef]; ring
      rw [this]; linarith
    have hzpow : z ^ (-((1 - γ) / γ)) = v j := by
      rw [Real.rpow_neg hz.le]
      have hp : 0 < z ^ ((1 - γ) / γ) := Real.rpow_pos_of_pos hz _
      field_simp; linarith
    have hdiff : v j / A ^ γ - v (j - 1) / A ^ γ = z * A ^ (-γ) := by
      rw [hAg, hzdef]; field_simp
    rw [hdiff, Real.mul_rpow hz.le (Real.rpow_nonneg hA0.le _), hzpow, hAexp, hA1, hAg, ← hA]
    field_simp


section Rfacts
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private lemma tailF_anti_R {x y : ℝ} (hxy : x ≤ y) : tailF μ y ≤ tailF μ x := by
  unfold tailF; linarith [(cdf μ).mono hxy]

private lemma tailF_nonneg_R (x : ℝ) : 0 ≤ tailF μ x := by
  unfold tailF; linarith [cdf_le_one μ x]

private lemma tailF_le_one_R (x : ℝ) : tailF μ x ≤ 1 := by
  unfold tailF; linarith [cdf_nonneg μ x]

private lemma tailF_meas_R : Measurable (tailF μ) := by
  have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
  unfold tailF; exact measurable_const.sub this

/-- `R x - R y = ∫_{(x,y]} F̄` and the two-sided bound. -/
private lemma R_diff (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {x y : ℝ} (hxy : x ≤ y) :
    tailF μ y * (y - x) ≤ (∫ u in Ioi x, tailF μ u) - ∫ u in Ioi y, tailF μ u ∧
      (∫ u in Ioi x, tailF μ u) - (∫ u in Ioi y, tailF μ u) ≤ tailF μ x * (y - x) := by
  have hsplit : (∫ u in Ioi x, tailF μ u) =
      (∫ u in Ioc x y, tailF μ u) + ∫ u in Ioi y, tailF μ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hxy]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint x).mono_set Ioc_subset_Ioi_self) (hint y)
  have hintIoc : IntegrableOn (tailF μ) (Ioc x y) := (hint x).mono_set Ioc_subset_Ioi_self
  have hvol : volume.real (Ioc x y) = y - x := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hsplit, add_sub_cancel_right]
  constructor
  · have := setIntegral_ge_of_const_le (c := tailF μ y) (f := tailF μ) measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (fun u hu => tailF_anti_R μ hu.2) hintIoc
    rw [hvol, smul_eq_mul] at this; linarith
  · have h := setIntegral_mono_on hintIoc (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun u hu => tailF_anti_R μ hu.1.le (y := u) (x := x))
    rw [setIntegral_const, hvol, smul_eq_mul] at h
    linarith

end Rfacts

private lemma endpoint_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ}
    (hx : IsRightEndpoint μ x) (hy : IsRightEndpoint μ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hy.2 x h; rw [hx.1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hx.2 y h; rw [hy.1] at this; exact absurd this (lt_irrefl _)

/-- Rewards lie below the end-point almost surely. -/
private lemma ae_le_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {xs : ℝ}
    (hxs : IsRightEndpoint μ xs) : ∀ᵐ x ∂μ, x ≤ xs := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬ a ≤ xs} = (Iic xs)ᶜ := by ext; simp
  rw [hset, prob_compl_eq_zero_iff measurableSet_Iic]
  have h1 := hxs.1
  rw [cdf_eq_real] at h1
  have : μ (Iic xs) ≠ ⊤ := measure_ne_top μ _
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-- For `γ < 0` and `a ≥ 0`, `x^{1/γ} + a x^{1/γ-1} = 1` has exactly one positive root. -/
private lemma root_exists_neg (γ : ℝ) (hγ : γ < 0) (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 < y → (y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = 0 ↔ y = x) := by
  set q := 1 / γ with hq
  have hq0 : q < 0 := by rw [hq]; exact one_div_neg.mpr hγ
  set f : ℝ → ℝ := fun y => y ^ q + a * y ^ (q - 1) with hf
  have hanti : StrictAntiOn f (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only [hf]
    have h1 : y ^ q < x ^ q := Real.rpow_lt_rpow_of_neg hx hxy hq0
    have h2 : y ^ (q - 1) ≤ x ^ (q - 1) :=
      (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)).le
    have := mul_le_mul_of_nonneg_left h2 ha
    linarith
  set M := (1 + a) ^ (-γ) with hM
  have hM1 : 1 ≤ M := Real.one_le_rpow (by linarith) (by linarith)
  have hf1 : 1 ≤ f 1 := by simp [hf]; linarith
  have hfM : f M ≤ 1 := by
    simp only [hf]
    have hMq : M ^ q = (1 + a)⁻¹ := by
      rw [hM, ← Real.rpow_mul (by linarith), hq]
      have : -γ * (1 / γ) = -1 := by rw [neg_mul, mul_one_div_cancel hγ.ne]
      rw [this, Real.rpow_neg_one]
    have hMq1 : M ^ (q - 1) ≤ M ^ q :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have : a * M ^ (q - 1) ≤ a * M ^ q := mul_le_mul_of_nonneg_left hMq1 ha
    have h1a : (0 : ℝ) < 1 + a := by linarith
    have : M ^ q + a * M ^ q = 1 := by rw [hMq]; field_simp
    linarith
  have hcont : ContinuousOn f (Icc 1 M) := by
    apply ContinuousOn.add
    · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by
        simp only [mem_Icc] at hx; simp; linarith))
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by
        simp only [mem_Icc] at hx; simp; linarith)))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hM1 hcont
    (show (1 : ℝ) ∈ Icc (f M) (f 1) from ⟨hfM, hf1⟩)
  have hxpos : 0 < x := by linarith [hx.1]
  refine ⟨x, hxpos, fun y hy => ?_⟩
  have e : y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = f y - 1 := by simp [hf, hq]
  rw [e, sub_eq_zero]
  constructor
  · intro hy1
    rw [← hfx] at hy1
    exact hanti.injOn (mem_Ioi.mpr hy) (mem_Ioi.mpr hxpos) hy1
  · rintro rfl; exact hfx

private lemma exists_vseq_neg (γ : ℝ) (hγ : γ < 0) : ∃ v : ℕ → ℝ, IsVSeq γ v := by
  classical
  let r : ℝ → ℝ := fun a => if h : 0 ≤ a then (root_exists_neg γ hγ a h).choose else 0
  have hr : ∀ a : ℝ, 0 ≤ a → 0 < r a ∧ ∀ y : ℝ, 0 < y →
      (y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = 0 ↔ y = r a) := by
    intro a ha
    simp only [r, dif_pos ha]
    exact (root_exists_neg γ hγ a ha).choose_spec
  let v : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 0
    (fun k vk => if k = 0 then 1 else vk + r vk) k
  have hv1 : v 1 = 1 := rfl
  have hvs : ∀ k : ℕ, 1 ≤ k → v (k + 1) = v k + r (v k) := by
    intro k hk
    show (if k = 0 then 1 else v k + r (v k)) = v k + r (v k)
    rw [if_neg (by omega)]
  have hpos : ∀ k : ℕ, 1 ≤ k → 1 ≤ v k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hv1]
    | succ k hk ih =>
      rw [hvs k hk]
      linarith [(hr (v k) (by linarith)).1]
  refine ⟨v, hv1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm : 1 ≤ m := by omega
  have hvm := hpos m hm
  obtain ⟨hrpos, hroot⟩ := hr (v m) (by linarith)
  rw [hvs m hm, add_sub_cancel_left]
  exact ⟨hrpos, hroot⟩

/-- The marginal value of a unit never exceeds the end-point: `V(t, j+1) ≤ V(t, j) + x*`. -/
private lemma dp_marg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {xs : ℝ} (hxs0 : 0 ≤ xs)
    (hle : ∀ᵐ x ∂μ, x ≤ xs) :
    ∀ t j : ℕ, dpVal μ t (j + 1) ≤ dpVal μ t j + xs := by
  have hdp := dp_facts μ hμ hmean
  have hI : ∀ τ : ℝ, ∫ x in Ici τ, x ∂μ ≤ xs * μ.real (Ici τ) := by
    intro τ
    have h := setIntegral_mono_ae (s := Ici τ) hmean.integrableOn (integrableOn_const
      (C := xs) (hs := measure_ne_top _ _)) hle
    rw [setIntegral_const, smul_eq_mul] at h
    linarith
  have hsum : ∀ τ : ℝ, μ.real (Ici τ) + μ.real (Iio τ) = 1 := by
    intro τ
    rw [← compl_Ici, measureReal_compl measurableSet_Ici]; simp
  intro t
  induction t with
  | zero => intro j; simp [dpVal]; exact hxs0
  | succ t ih =>
    have hI0 : ∀ τ : ℝ, 0 ≤ ∫ x in Ici τ, x ∂μ :=
      fun τ => integral_nonneg_of_ae (ae_restrict_of_ae (ae_nonneg_of μ hμ))
    have hbdd : ∀ j, BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
      intro j
      refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
      rintro _ ⟨τ, rfl⟩
      have h1 := setIntegral_le_integral (s := Ici (τ : ℝ)) hmean (ae_nonneg_of μ hμ)
      have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h4 := (hdp t j).1
      have h5 := (hdp t (j + 1)).1
      simp only
      nlinarith
    intro j
    cases j with
    | zero =>
      simp only [dpVal, zero_add]
      apply ciSup_le
      intro τ
      have h1 := hI τ
      have h0 : dpVal μ t 0 = 0 := dp_zero μ t
      have h2 : dpVal μ t 1 ≤ xs := by have := ih 0; simp only [h0, zero_add] at this; exact this
      have h3 := hsum τ
      have h6 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      rw [h0]
      nlinarith
    | succ j =>
      simp only [dpVal]
      apply ciSup_le
      intro τ
      have hle' := le_ciSup (hbdd j) τ
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 := hsum τ
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (τ : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      nlinarith


/-- Bernoulli above the fixed point: `c0 (Δ + t)^p ≥ -γ (gJ + t) + t`. -/
private lemma bern_up {γ c0 p gJ gj t : ℝ} (hγ : γ < 0) (hp1 : 1 ≤ p) (hpγ : p * -γ = 1 - γ)
    (hgj : 0 ≤ gj) (hΔ : 0 < gJ - gj) (hfix : -γ * gJ = c0 * (gJ - gj) ^ p)
    (ht : 0 ≤ t) : -γ * (gJ + t) + t ≤ c0 * (gJ - gj + t) ^ p := by
  set Δ := gJ - gj with hΔdef
  have hsplit : (Δ + t) ^ p = Δ ^ p * (1 + t / Δ) ^ p := by
    rw [← Real.mul_rpow hΔ.le (by positivity)]
    congr 1; field_simp
  have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ t / Δ by
    have : 0 ≤ t / Δ := by positivity
    linarith) hp1
  have hc0Δ : 0 ≤ c0 * Δ ^ p := by
    rw [← hfix]; have : 0 ≤ gJ := by linarith
    nlinarith
  have h1 : c0 * Δ ^ p * (1 + p * (t / Δ)) ≤ c0 * (Δ + t) ^ p := by
    rw [hsplit, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hb hc0Δ
  have h2 : c0 * Δ ^ p * (1 + p * (t / Δ)) = -γ * gJ + (1 - γ) * (gJ / Δ) * t := by
    rw [← hfix, ← hpγ]; field_simp; ring
  have h3 : (1 - γ) * t ≤ (1 - γ) * (gJ / Δ) * t := by
    have : 1 ≤ gJ / Δ := by rw [le_div_iff₀ hΔ]; linarith
    have h1γ : 0 ≤ 1 - γ := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h1γ ht)
    linarith
  linarith

/-- Below the fixed point: `c0 (Δ - t)^p < -γ gJ (1 - t/Δ)` for `0 < t < Δ`. -/
private lemma bern_down {γ c0 p gJ gj t : ℝ} (hγ : γ < 0) (hp1 : 1 < p)
    (hΔ : 0 < gJ - gj) (hfix : -γ * gJ = c0 * (gJ - gj) ^ p) (hc0 : 0 < c0)
    (ht : 0 < t) (htΔ : t < gJ - gj) :
    c0 * (gJ - gj - t) ^ p < -γ * gJ * (1 - t / (gJ - gj)) := by
  set Δ := gJ - gj with hΔdef
  have hu0 : 0 < 1 - t / Δ := by rw [sub_pos, div_lt_one hΔ]; exact htΔ
  have hu1 : 1 - t / Δ < 1 := by have : 0 < t / Δ := by positivity
                                 linarith
  have hsplit : (Δ - t) ^ p = Δ ^ p * (1 - t / Δ) ^ p := by
    rw [← Real.mul_rpow hΔ.le hu0.le]
    congr 1; field_simp
  have hlt : (1 - t / Δ) ^ p < (1 - t / Δ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 hp1
  rw [Real.rpow_one] at hlt
  have hΔp : 0 < Δ ^ p := Real.rpow_pos_of_pos hΔ p
  rw [hsplit, ← mul_assoc, hfix]
  exact mul_lt_mul_of_pos_left hlt (by positivity)

set_option maxHeartbeats 2000000 in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ))
    (xs : ℝ) (hxs : IsRightEndpoint μ xs) :
    ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      (fun n : ℕ => dpVal μ n k - (k * xs - v k / (1 - γ) ^ γ * (xs - U μ n)))
        =o[atTop] (fun n : ℕ => xs - U μ n) := by
  obtain ⟨hapos, -⟩ := weibull_endpoint_regVar μ hμ γ hγ hD xs hxs
  obtain ⟨hint, -⟩ := weibull_tail_integral μ hμ γ hγ hD xs hxs
  obtain ⟨A, hApos, hAU, hAs, hφlim⟩ := weibull_dp_normalization μ hμ γ hγ hD xs hxs
  obtain ⟨xs', hxs0', hxs', hUn⟩ := rightEndpoint_of_neg μ hμ γ hγ hD
  rw [endpoint_unique μ hxs' hxs] at hxs0' hUn
  have hxs0 : 0 < xs := hxs0'
  obtain ⟨v, hv⟩ := exists_vseq_neg γ hγ
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = -γ / (1 - γ) := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = -(1 - γ) / γ := ⟨_, rfl⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hc0 : 0 < c0 := by rw [hc0def]; exact div_pos (by linarith) h1γ
  have hp1 : 1 < p := by
    rw [hpdef, lt_div_iff_of_neg hγ]; linarith
  have hc0p : c0 * p = 1 := by
    rw [hc0def, hpdef]; field_simp; exact div_self hγ.ne
  have hpγ : p * -γ = 1 - γ := by rw [hpdef]; field_simp; exact div_self hγ.ne
  -- finite mean and a.e. bounds
  have hle := ae_le_endpoint μ hxs
  have hmean : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.of_mem_Icc 0 xs measurable_id.aemeasurable ?_
    filter_upwards [hle, ae_nonneg_of μ hμ] with x h1 h2
    exact ⟨h2, h1⟩
  have hdp := dp_facts μ hμ hmean
  have hmarg := dp_marg μ hμ hmean hxs0.le hle
  have hVle : ∀ n j : ℕ, dpVal μ n j ≤ j * xs := by
    intro n j
    induction j with
    | zero => rw [dp_zero]; simp
    | succ j ih => have := hmarg n j; push_cast; linarith
  -- the tail integral near the end-point
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s => ∫ u in Ioi (xs - s), tailF μ u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => tailF μ (xs - s) := ⟨_, rfl⟩
  have hgnn : ∀ s, 0 ≤ g s := fun s => by
    rw [hg]; simp only; unfold tailF; linarith [cdf_le_one μ (xs - s)]
  have hRd : ∀ s s', s ≤ s' → (s' - s) * g s ≤ R s' - R s ∧ R s' - R s ≤ (s' - s) * g s' := by
    intro s s' hss
    have h := R_diff μ hint (show xs - s' ≤ xs - s by linarith)
    rw [hR, hg]
    simp only
    rw [show xs - s - (xs - s') = s' - s by ring] at h
    constructor <;> linarith [h.1, h.2]
  have hR0 : R 0 = 0 := by
    rw [hR]; simp only [sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun u hu => by
      have h1 := (cdf μ).mono (le_of_lt (mem_Ioi.mp hu))
      rw [hxs.1] at h1
      show tailF μ u = 0
      unfold tailF; linarith [cdf_le_one μ u])]
    simp
  have hRmono : ∀ s s', s ≤ s' → R s ≤ R s' := by
    intro s s' h; have := (hRd s s' h).1; have := mul_nonneg (sub_nonneg.mpr h) (hgnn s); linarith
  have hRnn : ∀ s, 0 ≤ s → 0 ≤ R s := fun s hs => hR0 ▸ hRmono 0 s hs
  have hRle : ∀ s, 0 ≤ s → R s ≤ s * g s := by
    intro s hs; have := (hRd 0 s hs).2; rw [hR0] at this; linarith
  have hψmono : ∀ s s', 0 < s → s ≤ s' → R s / s ≤ R s' / s' := by
    intro s s' hs hss
    have h1 := (hRd s s' hss).1
    have h2 := hRle s hs.le
    rw [div_le_div_iff₀ hs (by linarith)]
    have : (s' - s) * R s ≤ (s' - s) * (s * g s) := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  -- chord bounds for R
  have hchord_le : ∀ a d D : ℝ, 0 < a → 0 ≤ d → d ≤ D → 0 < D → R (a * d) ≤ d / D * R (a * D) := by
    intro a d D ha hd hdD hD
    rcases hd.lt_or_eq with hd' | hd'
    · have := hψmono (a * d) (a * D) (mul_pos ha hd') (mul_le_mul_of_nonneg_left hdD ha.le)
      rw [div_le_div_iff₀ (mul_pos ha hd') (mul_pos ha hD)] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      nlinarith [hRnn (a * d) (by positivity)]
    · rw [← hd', mul_zero, hR0, zero_div, zero_mul]
  have hchord_ge : ∀ a d D : ℝ, 0 < a → 0 < D → D ≤ d → d / D * R (a * D) ≤ R (a * d) := by
    intro a d D ha hD hDd
    have := hψmono (a * D) (a * d) (mul_pos ha hD) (mul_le_mul_of_nonneg_left hDd ha.le)
    rw [div_le_div_iff₀ (mul_pos ha hD) (mul_pos ha (by linarith))] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith
  -- φ
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℝ → ℝ,
      φ = fun (n : ℕ) (y : ℝ) => (n : ℝ) * R (A (n - 1) * y) / A n := ⟨_, rfl⟩
  have hφ : ∀ y, 0 < y → Tendsto (fun n => φ n y) atTop (nhds (c0 * y ^ p)) := by
    intro y hy; rw [hφdef, hR, hc0def, hpdef]; exact hφlim y hy
  have hφnn : ∀ n y, 0 ≤ y → 0 ≤ φ n y := by
    intro n y hy; rw [hφdef]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hRnn _ (mul_nonneg (hApos _).le hy)))
      (hApos n).le
  have hφmono : ∀ n y1 y2, y1 ≤ y2 → φ n y1 ≤ φ n y2 := by
    intro n y1 y2 h; rw [hφdef]
    have := hRmono _ _ (mul_le_mul_of_nonneg_left h (hApos (n - 1)).le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
      (hApos n).le
  have hφle : ∀ n d D, 0 ≤ d → d ≤ D → 0 < D → φ n d ≤ d / D * φ n D := by
    intro n d D hd hdD hD; rw [hφdef]; simp only
    have := hchord_le (A (n - 1)) d D (hApos _) hd hdD hD
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (hApos n)]
    nlinarith
  have hφge : ∀ n d D, 0 < D → D ≤ d → d / D * φ n D ≤ φ n d := by
    intro n d D hD hDd; rw [hφdef]; simp only
    have := hchord_ge (A (n - 1)) d D (hApos _) hD hDd
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (hApos n)]
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n) := ⟨_, rfl⟩
  have hs : Tendsto s atTop (nhds γ) := by rw [hsdef]; exact hAs
  have hsneg : ∀ᶠ n : ℕ in atTop, s n < 0 := hs.eventually (gt_mem_nhds hγ)
  have hU0 : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
    have := hUn.const_sub xs; rwa [sub_self] at this
  have hA0 : Tendsto A atTop (nhds 0) := by
    have := hAU.mul hU0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < xs - U μ n := hapos n (by linarith)
    field_simp
  -- A(n-1)/A(n) → 1
  have hAr : Tendsto (fun n : ℕ => A (n - 1) / A n) atTop (nhds 1) := by
    have h := hs.mul (tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero] at h
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hsdef]; field_simp; ring
  -- the recursion in normalized form
  have hkey : ∀ j : ℕ, ∀ n : ℕ, 2 ≤ n →
      (((j + 1 : ℕ) : ℝ) * xs - dpVal μ n (j + 1)) / A n -
        (((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1) =
      (-(s n) * ((((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1)) -
        φ n ((((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1) -
          (((j : ℕ) : ℝ) * xs - dpVal μ (n - 1) j) / A (n - 1))) / n := by
    intro j n hn
    have h62 := lemma_6_2 μ hμ hmean n (j + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h62
    have hA1 := hApos (n - 1)
    have hA0' := hApos n
    have harg : dpVal μ (n - 1) (j + 1) - dpVal μ (n - 1) j = xs - A (n - 1) *
        ((((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1) -
          (((j : ℕ) : ℝ) * xs - dpVal μ (n - 1) j) / A (n - 1)) := by
      push_cast; field_simp; ring
    rw [harg] at h62
    have e3 : φ n ((((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1) -
          (((j : ℕ) : ℝ) * xs - dpVal μ (n - 1) j) / A (n - 1)) =
        n * (∫ u in Ioi (xs - A (n - 1) *
          ((((j + 1 : ℕ) : ℝ) * xs - dpVal μ (n - 1) (j + 1)) / A (n - 1) -
          (((j : ℕ) : ℝ) * xs - dpVal μ (n - 1) j) / A (n - 1))), tailF μ u) / A n := by
      rw [hφdef, hR]
    rw [e3, h62]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [hsdef]; simp only
    field_simp
    ring
  -- Lagrangian lower bound for one unit
  have hlo1 : ∃ lo : ℝ, 0 < lo ∧ ∀ᶠ n : ℕ in atTop, lo ≤ (xs - dpVal μ n 1) / A n := by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 * c0) ^ (-(1 / (p - 1))) := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; positivity
    have hyp : c0 * y ^ p = y / 2 := by
      have e1 : y ^ p = y * y ^ (p - 1) := by
        rw [show p = 1 + (p - 1) by ring, Real.rpow_add hy0, Real.rpow_one]; ring_nf
      have e2 : y ^ (p - 1) = (2 * c0)⁻¹ := by
        rw [hy, ← Real.rpow_mul (by positivity)]
        have : -(1 / (p - 1)) * (p - 1) = -1 := by
          have : p - 1 ≠ 0 := by linarith
          field_simp
        rw [this, Real.rpow_neg_one]
      rw [e1, e2]; field_simp
    have hT : Tendsto (fun m : ℕ => (m : ℝ) * R (A m * y) / A m) atTop (nhds (c0 * y ^ p)) := by
      have h1 := (hφ y hy0).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds 1) := by
        have := tendsto_natCast_div_add_atTop (1 : ℝ)
        exact this
      have h3 : Tendsto (fun m : ℕ => A (m + 1) / A m) atTop (nhds 1) := by
        have := (hAr.comp (tendsto_add_atTop_nat 1)).inv₀ one_ne_zero
        rw [inv_one] at this
        refine this.congr (fun m => ?_)
        simp only [Function.comp, Nat.add_sub_cancel, inv_div]
      have := (h1.mul h2).mul h3
      rw [mul_one, mul_one] at this
      refine this.congr (fun m => ?_)
      simp only [Function.comp, hφdef, Nat.add_sub_cancel]
      have := hApos m; have := hApos (m + 1)
      push_cast
      field_simp
    refine ⟨y / 4, by positivity, ?_⟩
    filter_upwards [hT.eventually (gt_mem_nhds (show c0 * y ^ p < 3 * y / 4 by rw [hyp]; linarith)),
      hA0.eventually (gt_mem_nhds (show (0 : ℝ) < xs / y by positivity))] with m h1 h2
    have hAy : A m * y < xs := by rw [lt_div_iff₀ hy0] at h2; exact h2
    have hub := dp_upper μ hμ hmean (s := xs - A m * y) (by linarith) m 1
    have hRA : (∫ u in Ioi (xs - A m * y), tailF μ u) = R (A m * y) := by rw [hR]
    rw [hRA] at hub
    have hAm := hApos m
    rw [le_div_iff₀ hAm]
    have : (m : ℝ) * R (A m * y) < 3 * y / 4 * A m := by
      rw [div_lt_iff₀ hAm] at h1; linarith
    push_cast at hub
    nlinarith
  obtain ⟨lo, hlo0, hlo⟩ := hlo1
  have hgpos : ∀ j : ℕ, 1 ≤ j → 0 < gS γ v j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have := (g_facts γ hγ.ne (by linarith) v hv 1 le_rfl).1
      simpa [gS] using this
    | succ j hj ih =>
      have := (g_facts γ hγ.ne (by linarith) v hv (j + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at this
      linarith
  have hTlim : ∀ D, 0 < D → Tendsto (fun n => -(s n) * D - φ n D) atTop
      (nhds (-γ * D - c0 * D ^ p)) :=
    fun D hD => (hs.neg.mul tendsto_const_nhds).sub (hφ D hD)
  have hmain : ∀ j : ℕ, Tendsto (fun n : ℕ => (((j : ℕ) : ℝ) * xs - dpVal μ n j) / A n) atTop
      (nhds (gS γ v j)) := by
    intro j
    induction j with
    | zero => simp [dp_zero, gS]
    | succ j ih =>
      have hgf := g_facts γ hγ.ne (by linarith) v hv (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hgf
      obtain ⟨hgg, hgeq⟩ := hgf
      obtain ⟨gJ, hgJ⟩ : ∃ gJ, gJ = gS γ v (j + 1) := ⟨_, rfl⟩
      obtain ⟨gj, hgj⟩ : ∃ gj, gj = gS γ v j := ⟨_, rfl⟩
      rw [← hgJ, ← hgj] at hgeq hgg
      rw [← hgj] at ih
      rw [← hgJ]
      obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ,
          x = fun n => (((j + 1 : ℕ) : ℝ) * xs - dpVal μ n (j + 1)) / A n := ⟨_, rfl⟩
      obtain ⟨x', hx'def⟩ : ∃ x' : ℕ → ℝ,
          x' = fun n => (((j : ℕ) : ℝ) * xs - dpVal μ n j) / A n := ⟨_, rfl⟩
      have hx' : Tendsto x' atTop (nhds gj) := by rw [hx'def]; exact ih
      have hx'1 : Tendsto (fun n => x' (n - 1)) atTop (nhds gj) :=
        hx'.comp (tendsto_sub_atTop_nat 1)
      have hx0 : ∀ n, 0 ≤ x n := fun n => by
        rw [hxdef]; exact div_nonneg (by linarith [hVle n (j + 1)]) (hApos n).le
      have hx'0 : ∀ n, 0 ≤ x' n := fun n => by
        rw [hx'def]; exact div_nonneg (by linarith [hVle n j]) (hApos n).le
      have hd0 : ∀ n, 0 ≤ x n - x' n := fun n => by
        rw [hxdef, hx'def]; simp only
        rw [← sub_div]
        apply div_nonneg _ (hApos n).le
        have := hmarg n j
        push_cast; linarith
      have hgj0 : 0 ≤ gj := ge_of_tendsto' hx' hx'0
      have hΔ : 0 < gJ - gj := by linarith
      have hfix : -γ * gJ = c0 * (gJ - gj) ^ p := by
        rw [hc0def, hpdef, neg_div]
        have e : -γ * gJ = -(γ * gJ) := by ring
        rw [e, hgeq]; ring
      have hk : ∀ n, 2 ≤ n → x n - x (n - 1) =
          (-(s n) * x (n - 1) - φ n (x (n - 1) - x' (n - 1))) / n := by
        intro n hn; rw [hxdef, hx'def]; exact hkey j n hn
      -- the numerator compared with its chord bounds
      have hlowb : ∀ n D, 0 < D → x (n - 1) - x' (n - 1) ≤ D →
          -(s n) * x' (n - 1) + (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) ≤
            -(s n) * x (n - 1) - φ n (x (n - 1) - x' (n - 1)) := by
        intro n D hD h2
        have h := hφle n (x (n - 1) - x' (n - 1)) D (hd0 _) h2 hD
        have e : (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) =
            -(s n) * (x (n - 1) - x' (n - 1)) - (x (n - 1) - x' (n - 1)) / D * φ n D := by
          field_simp
        rw [e]; linarith
      have hupb : ∀ n D, 0 < D → D ≤ x (n - 1) - x' (n - 1) →
          -(s n) * x (n - 1) - φ n (x (n - 1) - x' (n - 1)) ≤
            -(s n) * x' (n - 1) + (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) := by
        intro n D hD h2
        have h := hφge n (x (n - 1) - x' (n - 1)) D hD h2
        have e : (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) =
            -(s n) * (x (n - 1) - x' (n - 1)) - (x (n - 1) - x' (n - 1)) / D * φ n D := by
          field_simp
        rw [e]; linarith
      -- push down above the fixed point
      have hup : ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
          gJ + ε ≤ x (n - 1) → x n - x (n - 1) ≤ -(η / n) := by
        intro ε hε
        obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = gJ - gj + ε / 2 := ⟨_, rfl⟩
        have hD : 0 < D := by rw [hDdef]; linarith
        have hbern := bern_up hγ hp1.le hpγ hgj0 hΔ hfix (show 0 ≤ ε / 2 by linarith)
        rw [← hDdef] at hbern
        have hTneg : -γ * D - c0 * D ^ p < 0 := by
          have : -γ * D ≤ -γ * (gJ + ε / 2) := by
            rw [hDdef]; have : 0 < -γ := by linarith
            nlinarith
          linarith
        have hval : -γ * gj + (-γ * D - c0 * D ^ p) ≤ -(ε / 2) := by
          have : -γ * gj + -γ * D = -γ * (gJ + ε / 2) := by rw [hDdef]; ring
          linarith
        have hlim : Tendsto (fun n => -(s n) * x' (n - 1) + (-(s n) * D - φ n D)) atTop
            (nhds (-γ * gj + (-γ * D - c0 * D ^ p))) :=
          (hs.neg.mul hx'1).add (hTlim D hD)
        refine ⟨ε / 4, by positivity, ?_⟩
        filter_upwards [eventually_ge_atTop 2,
          hlim.eventually (gt_mem_nhds (show -γ * gj + (-γ * D - c0 * D ^ p) < -(ε / 4) by linarith)),
          hx'1.eventually (gt_mem_nhds (show gj < gj + ε / 2 by linarith)),
          (hTlim D hD).eventually (gt_mem_nhds hTneg)] with n hn hl hx'n hTn
        intro hxge
        rw [hk n hn]
        have hdD : D ≤ x (n - 1) - x' (n - 1) := by rw [hDdef]; linarith
        have hb := hupb n D hD hdD
        have hge1 : 1 ≤ (x (n - 1) - x' (n - 1)) / D := by rw [le_div_iff₀ hD]; linarith
        have hT : (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) ≤ -(s n) * D - φ n D := by
          nlinarith
        have hnum : -(s n) * x (n - 1) - φ n (x (n - 1) - x' (n - 1)) ≤ -(ε / 4) := by linarith
        have : -(ε / 4 / (n : ℝ)) = -(ε / 4) / n := by ring
        rw [this]
        exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      -- boundedness
      obtain ⟨η1, hη1, hcapdown⟩ := hup 1 one_pos
      have hsn0 : Tendsto (fun n : ℕ => -(s n) * (gJ + 1) / n) atTop (nhds 0) := by
        have := (hs.neg.mul_const (gJ + 1)).div_atTop tendsto_natCast_atTop_atTop
        exact this
      have hstep : ∀ᶠ n : ℕ in atTop, (gJ + 1 ≤ x (n - 1) → x n ≤ x (n - 1)) ∧
          (x (n - 1) < gJ + 1 → x n ≤ gJ + 1 + 1) := by
        filter_upwards [hcapdown, eventually_ge_atTop 2, hsneg,
          hsn0.eventually (gt_mem_nhds one_pos)] with n h1 hn hsn h4
        constructor
        · intro hM
          have := h1 hM
          have : 0 ≤ η1 / (n : ℝ) := by positivity
          linarith
        · intro hM
          have hk' := hk n hn
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hnpos : (0 : ℝ) < n := by linarith
          have hφ0 := hφnn n _ (hd0 (n - 1))
          have hsx : -(s n) * x (n - 1) ≤ -(s n) * (gJ + 1) :=
            mul_le_mul_of_nonneg_left hM.le (by linarith)
          have : x n - x (n - 1) ≤ -(s n) * (gJ + 1) / n := by
            rw [hk']
            exact div_le_div_of_nonneg_right (by linarith) hnpos.le
          linarith
      obtain ⟨C, hC⟩ := bdd_of_cap x hx0 (gJ + 1) hstep
      -- increments tend to zero
      have hinc : Tendsto (fun n : ℕ => x n - x (n - 1)) atTop (nhds 0) := by
        have hbd : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n : ℕ => x (n - 1)) :=
          isBoundedUnder_of ⟨C, fun n => by
            simp only [Function.comp, Real.norm_eq_abs]; exact hC (n - 1)⟩
        have t0 : Tendsto (fun n : ℕ => -(s n / n)) atTop (nhds 0) := by
          have := (hs.div_atTop tendsto_natCast_atTop_atTop).neg
          rwa [neg_zero] at this
        have t1 : Tendsto (fun n : ℕ => -(s n / n) * x (n - 1)) atTop (nhds 0) :=
          t0.zero_mul_isBoundedUnder_le hbd
        have hC1 : 0 < C + 1 := by have := hC 0; have := abs_nonneg (x 0); linarith
        have hφC : Tendsto (fun n : ℕ => φ n (C + 1) / n) atTop (nhds 0) :=
          (hφ (C + 1) hC1).div_atTop tendsto_natCast_atTop_atTop
        have t2 : Tendsto (fun n : ℕ => φ n (x (n - 1) - x' (n - 1)) / n) atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφC
            (Eventually.of_forall fun n => div_nonneg (hφnn _ _ (hd0 _)) (Nat.cast_nonneg _)) ?_
          refine Eventually.of_forall fun n => ?_
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply hφmono
          have := hC (n - 1); have := le_abs_self (x (n - 1)); have := hx'0 (n - 1)
          linarith
        have := t1.sub t2
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [hk n hn]
        have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
        field_simp
      -- push up below the fixed point
      have hlo' : ∀ ε, 0 < ε → ε < gJ - gj → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
          x (n - 1) ≤ gJ - ε → η / n ≤ x n - x (n - 1) := by
        intro ε hε hεΔ
        obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = gJ - gj - ε / 2 := ⟨_, rfl⟩
        have hD : 0 < D := by rw [hDdef]; linarith
        have hbd := bern_down hγ hp1 hΔ hfix hc0 (show 0 < ε / 2 by linarith)
          (show ε / 2 < gJ - gj by linarith)
        rw [← hDdef] at hbd
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · -- one unit: x' = 0
          subst hj0
          have hgj00 : gj = 0 := by rw [hgj]; simp [gS]
          have hx'z : ∀ n, x' n = 0 := fun n => by rw [hx'def]; simp [dp_zero]
          have hm : 0 < -γ * D - c0 * D ^ p := by
            have hgJ0 : gJ ≠ 0 := by
              have := hΔ; rw [hgj00, sub_zero] at this; exact this.ne'
            have : -γ * gJ * (1 - ε / 2 / (gJ - gj)) = -γ * D := by
              rw [hDdef, hgj00, sub_zero]; field_simp
            linarith
          refine ⟨lo / D * ((-γ * D - c0 * D ^ p) / 2), by positivity, ?_⟩
          have hlo1' : ∀ᶠ n : ℕ in atTop, lo ≤ x (n - 1) := by
            have := (tendsto_sub_atTop_nat 1).eventually hlo
            filter_upwards [this] with n hn
            rw [hxdef]; simpa using hn
          filter_upwards [eventually_ge_atTop 2, hlo1',
            (hTlim D hD).eventually (lt_mem_nhds (show (-γ * D - c0 * D ^ p) / 2 <
              -γ * D - c0 * D ^ p by linarith))] with n hn hlon hTn
          intro hxle
          rw [hk n hn]
          have hdD : x (n - 1) - x' (n - 1) ≤ D := by rw [hx'z, hDdef, hgj00]; linarith
          have hb := hlowb n D hD hdD
          rw [hx'z, mul_zero, zero_add, sub_zero] at hb
          rw [hx'z, sub_zero]
          have h1 : lo / D * ((-γ * D - c0 * D ^ p) / 2) ≤ x (n - 1) / D * (-(s n) * D - φ n D) := by
            have : lo / D ≤ x (n - 1) / D := div_le_div_of_nonneg_right hlon hD.le
            have : 0 ≤ (-γ * D - c0 * D ^ p) / 2 := by linarith
            have : 0 ≤ x (n - 1) / D := div_nonneg (hx0 _) hD.le
            nlinarith
          exact div_le_div_of_nonneg_right (le_trans h1 hb) (Nat.cast_nonneg _)
        · -- several units: gj > 0
          have hgjpos : 0 < gj := by rw [hgj]; exact hgpos j hj0
          set m1 := -γ * gj with hm1
          set m2 := -γ * gj + (-γ * D - c0 * D ^ p) with hm2
          have hm1pos : 0 < m1 := by rw [hm1]; nlinarith
          have hm2pos : 0 < m2 := by
            have e : -γ * gJ * (1 - ε / 2 / (gJ - gj)) =
                -γ * (gJ - ε / 2) + γ * (ε / 2) * (gj / (gJ - gj)) := by
              field_simp; ring
            have : 0 < -γ * (ε / 2) * (gj / (gJ - gj)) := by
              have : 0 < gj / (gJ - gj) := div_pos hgjpos hΔ
              have : 0 < -γ := by linarith
              positivity
            have e2 : -γ * gj + -γ * D = -γ * (gJ - ε / 2) := by rw [hDdef]; ring
            rw [hm2]; linarith
          refine ⟨min m1 m2 / 2, by positivity, ?_⟩
          have hlim1 : Tendsto (fun n => -(s n) * x' (n - 1)) atTop (nhds m1) := hs.neg.mul hx'1
          have hlim2 : Tendsto (fun n => -(s n) * x' (n - 1) + (-(s n) * D - φ n D)) atTop
              (nhds m2) := (hs.neg.mul hx'1).add (hTlim D hD)
          filter_upwards [eventually_ge_atTop 2,
            hlim1.eventually (lt_mem_nhds (show min m1 m2 / 2 < m1 by
              have := min_le_left m1 m2; linarith)),
            hlim2.eventually (lt_mem_nhds (show min m1 m2 / 2 < m2 by
              have := min_le_right m1 m2; linarith)),
            hx'1.eventually (lt_mem_nhds (show gj - ε / 2 < gj by linarith))] with n hn h1 h2 hx'n
          intro hxle
          rw [hk n hn]
          have hdD : x (n - 1) - x' (n - 1) ≤ D := by rw [hDdef]; linarith
          have hb := hlowb n D hD hdD
          have hlam0 : 0 ≤ (x (n - 1) - x' (n - 1)) / D := div_nonneg (hd0 _) hD.le
          have hlam1 : (x (n - 1) - x' (n - 1)) / D ≤ 1 := by rw [div_le_one hD]; exact hdD
          have hnum : min m1 m2 / 2 ≤ -(s n) * x (n - 1) - φ n (x (n - 1) - x' (n - 1)) := by
            rcases le_or_gt 0 (-(s n) * D - φ n D) with hT | hT
            · have : 0 ≤ (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) :=
                mul_nonneg hlam0 hT
              linarith
            · have : (-(s n) * D - φ n D) ≤ (x (n - 1) - x' (n - 1)) / D * (-(s n) * D - φ n D) := by
                nlinarith
              linarith
          exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      have := drift_tendsto x gJ (gJ - gj) hΔ hinc (fun ε hε _ => hup ε hε) hlo'
      rw [hxdef] at this
      exact this
  refine ⟨v, hv, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hpos2 : ∀ᶠ n : ℕ in atTop, 0 < xs - U μ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact hapos n (by linarith)
  have h1 := ((hmain k).mul hAU).neg.add (tendsto_const_nhds (x := v k / (1 - γ) ^ γ))
  have hgk : gS γ v k = v k / (1 - γ) ^ γ := by simp [gS, hk0]
  rw [hgk, mul_one, neg_add_cancel] at h1
  rw [isLittleO_iff_tendsto']
  · refine h1.congr' ?_
    filter_upwards [hpos2] with n hn
    have := hApos n
    field_simp
    ring
  · filter_upwards [hpos2] with n hn h0
    exact absurd h0 hn.ne'
