-- Prove2me | solution 1 for MultiunitProphetEVT.proposition_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:47:00.829487+00:00
-- url     : https://prove2.me/submissions/58b4d017-e0e9-4590-880d-50df65ec65ee

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Theorems.hex_24.hex_df.Thm_MultiunitProphetEVT_lemma_6_2
import Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
import Theorems.hex_e1.hex_03.Thm_MultiunitProphetEVT_gumbel_U_ratio
import Theorems.hex_d7.hex_0e.Thm_MultiunitProphetEVT_gumbel_tail_integral
import Theorems.hex_5b.hex_93.Thm_MultiunitProphetEVT_gumbel_mean_finite
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos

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

private lemma U_mono' (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    U μ s ≤ U μ t := by
  unfold U
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply quantile_mono μ
  · rw [sub_pos, div_lt_one hs0]; exact hs
  · have : 0 < 1 / t := by positivity
    linarith
  · have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
    linarith

/-- `j · V(m, 1) ≤ V(j m, j)`. -/
private lemma dp_blocks (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (m : ℕ) :
    ∀ j : ℕ, (j : ℝ) * dpVal μ m 1 ≤ dpVal μ (j * m) j := by
  intro j
  induction j with
  | zero => simp [dpVal]
  | succ j ih =>
    have h := dp_super μ hμ hmean (j * m) j m
    rw [show m + j * m = (j + 1) * m by ring] at h
    push_cast
    linarith

/-- Gumbel upper bound shared by both propositions: for `c > 1`, eventually
`V^dp(n, k) ≤ (k c + ε) U(n)`. -/
private lemma gumbel_dp_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) (k : ℕ) {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, dpVal μ n k ≤ (k * c + ε) * U μ n := by
  have hmean := gumbel_mean_finite μ hμ hD
  obtain ⟨-, hneg⟩ := gumbel_tail_integral μ hμ hD
  filter_upwards [(hneg c hc).eventually (gt_mem_nhds hε), U_eventually_pos μ hμ 0 hD]
    with n hn hU
  have hs : 0 ≤ c * U μ n := by positivity
  have h := dp_upper μ hμ hmean hs n k
  rw [div_lt_iff₀ hU] at hn
  nlinarith

/-- Gumbel lower bound for the DP: for every `C > 0`, eventually
`V^dp(n, k) ≥ k (1 - e^{-C}) U(n / (2 k C))`. -/
private lemma gumbel_dp_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * (1 - Real.exp (-C)) * U μ (1 / (2 * k * C) * n) ≤
      dpVal μ n k := by
  have hmean := gumbel_mean_finite μ hμ hD
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (U_eventually_pos μ hμ 0 hD)
  -- choose n large so that n/(2kC) > max(1, N0 + 2) and n ≥ 2k
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * k * C * ((N0 : ℝ) + 2) + 2 * k)
  filter_upwards [eventually_ge_atTop M] with n hn
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast hn
  set m := n / k with hm
  have hkm : k * m ≤ n := Nat.mul_div_le n k
  have hmge : (n : ℝ) / (2 * k) ≤ m := by
    have h1 : (n : ℝ) < k * (m + 1) := by
      have := Nat.lt_mul_div_succ n (show 0 < k by omega)
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : (2 * k : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ 2 * k * C * ((N0 : ℝ) + 2) := by positivity
      linarith
    nlinarith
  set s := 1 / (2 * k * C) * (n : ℝ) with hs
  have hsN : (N0 : ℝ) + 2 ≤ s := by
    rw [hs, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ 2 * k := by positivity
    nlinarith
  have hs1 : 1 < s := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg N0
                         linarith
  have hsm : s ≤ m / C := by
    rw [hs, le_div_iff₀ hC]
    have : 1 / (2 * k * C) * (n : ℝ) * C = n / (2 * k) := by field_simp
    rw [this]; exact hmge
  set u := U μ (m / C) with hu
  have hUs0 : 0 < U μ s := by
    have h1 := hN0 (N0 + 2) (by omega)
    push_cast at h1
    have hN0' : (0 : ℝ) ≤ N0 := Nat.cast_nonneg N0
    exact lt_of_lt_of_le h1 (U_mono' μ (by linarith) hsN)
  have hsu : U μ s ≤ u := U_mono' μ hs1 hsm
  have hu0 : 0 ≤ u := le_trans hUs0.le hsu
  have hmC : 1 < (m : ℝ) / C := lt_of_lt_of_le hs1 hsm
  have hp := tail_ge μ hmC
  -- single-unit bound
  have h1 := dp_single μ hμ hmean hu0 m
  have hp1 : μ.real (Ici u) ≤ 1 := measureReal_le_one
  have hmpos : (0 : ℝ) < m := by
    have : (0 : ℝ) < m / C := by linarith
    rwa [div_pos_iff_of_pos_right hC] at this
  have hpow : (1 - μ.real (Ici u)) ^ m ≤ Real.exp (-C) := by
    have hq0 : 0 ≤ 1 - μ.real (Ici u) := by linarith
    have hq1 : 1 - μ.real (Ici u) ≤ Real.exp (-(C / m)) := by
      have := Real.add_one_le_exp (-(C / m))
      have : 1 / (m / C) = C / m := by field_simp
      rw [this] at hp
      linarith
    calc (1 - μ.real (Ici u)) ^ m ≤ (Real.exp (-(C / m))) ^ m := pow_le_pow_left₀ hq0 hq1 m
      _ = Real.exp (-C) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : u * (1 - Real.exp (-C)) ≤ dpVal μ m 1 := by nlinarith
  have h3 := dp_blocks μ hμ hmean m k
  have h4 := dp_mono_t μ hμ hmean k (show k * m ≤ n by exact hkm)
  have hexp : 0 ≤ 1 - Real.exp (-C) := by
    have := Real.exp_le_one_iff.mpr (show -C ≤ 0 by linarith)
    linarith
  have h5 : (k : ℝ) * (1 - Real.exp (-C)) * U μ s ≤ k * (u * (1 - Real.exp (-C))) := by
    have : U μ s * (1 - Real.exp (-C)) ≤ u * (1 - Real.exp (-C)) :=
      mul_le_mul_of_nonneg_right hsu hexp
    nlinarith
  have h6 : (k : ℝ) * (u * (1 - Real.exp (-C))) ≤ k * dpVal μ m 1 :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  calc (k : ℝ) * (1 - Real.exp (-C)) * U μ (1 / (2 * k * C) * n) ≤ k * dpVal μ m 1 := by
        rw [← hs]; linarith
    _ ≤ dpVal μ (k * m) k := h3
    _ ≤ dpVal μ n k := h4

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => dpVal μ n k - k * U μ n) =o[atTop] (fun n : ℕ => U μ n) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hUpos := U_eventually_pos μ hμ 0 hD
  have hratio := gumbel_U_ratio μ hμ hD
  have hlim : Tendsto (fun n : ℕ => dpVal μ n k / U μ n) atTop (nhds (k : ℝ)) := by
    rw [tendsto_order]
    constructor
    · intro l hl
      by_cases hl0 : l < 0
      · filter_upwards [hUpos] with n hn
        have hmean := gumbel_mean_finite μ hμ hD
        have := (dp_facts μ hμ hmean n k).1
        exact lt_of_lt_of_le hl0 (div_nonneg this hn.le)
      push Not at hl0
      set C := 2 * k / (k - l) with hC
      have hkl : 0 < (k : ℝ) - l := by linarith
      have hCpos : 0 < C := by positivity
      set A := (k : ℝ) * (1 - Real.exp (-C)) with hA
      have hexpC : Real.exp (-C) ≤ 1 / (C + 1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp C])
      have hAl : l < A := by
        have h1 : (k : ℝ) / (C + 1) < k - l := by
          rw [div_lt_iff₀ (by positivity), hC]
          have : (k : ℝ) - l ≠ 0 := hkl.ne'
          field_simp
          nlinarith
        have : (k : ℝ) * Real.exp (-C) ≤ k / (C + 1) := by
          calc (k : ℝ) * Real.exp (-C) ≤ k * (1 / (C + 1)) :=
                mul_le_mul_of_nonneg_left hexpC hkpos.le
            _ = k / (C + 1) := by ring
        rw [hA]; nlinarith
      have hApos : 0 < A := lt_of_le_of_lt hl0 hAl
      have hr := (hratio (1 / (2 * k * C)) (by positivity)).comp tendsto_natCast_atTop_atTop
      have hlA : l / A < 1 := by rw [div_lt_one hApos]; exact hAl
      filter_upwards [gumbel_dp_lower μ hμ hD hk hCpos, hr.eventually (lt_mem_nhds hlA), hUpos]
        with n h1 h2 hn
      simp only [Function.comp] at h2
      rw [div_lt_div_iff₀ hApos hn] at h2
      rw [lt_div_iff₀ hn]
      nlinarith
    · intro u hu
      set c := (1 + u / k) / 2 with hc
      have hc1 : 1 < c := by
        rw [hc]; have : 1 < u / k := by rw [lt_div_iff₀ hkpos]; linarith
        linarith
      have hkc : (k : ℝ) * c < u := by
        rw [hc]; field_simp; linarith
      set ε := (u - k * c) / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      filter_upwards [gumbel_dp_upper μ hμ hD k hc1 hε0, hUpos] with n h1 hn
      rw [div_lt_iff₀ hn]
      have : (k : ℝ) * c + ε < u := by rw [hε]; linarith
      nlinarith
  rw [isLittleO_iff_tendsto']
  · have := hlim.sub (tendsto_const_nhds (x := (k : ℝ)))
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hUpos] with n hn
    field_simp
  · filter_upwards [hUpos] with n hn h0
    exact absurd h0 hn.ne'
