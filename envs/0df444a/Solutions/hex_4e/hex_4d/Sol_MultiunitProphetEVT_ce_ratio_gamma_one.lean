-- Prove2me | solution 1 for MultiunitProphetEVT.ce_ratio_gamma_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:01.994508+00:00
-- url     : https://prove2.me/submissions/f04fecf4-f1f3-48bd-953d-edd2003eb932

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_99.hex_b6.Thm_MultiunitProphetEVT_tail_integrable_of_mean
import Theorems.hex_c6.hex_a5.Thm_MultiunitProphetEVT_gamma_one_U_negligible
import Theorems.hex_96.hex_2e.Thm_MultiunitProphetEVT_gamma_one_prophet

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma tailF_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ u, 0 ≤ tailF μ u) ∧ (∀ u, tailF μ u ≤ 1) ∧ Antitone (tailF μ) ∧ Measurable (tailF μ) := by
  have h1 : ∀ u, 0 ≤ tailF μ u := fun u => by unfold tailF; linarith [cdf_le_one μ u]
  have h2 : ∀ u, tailF μ u ≤ 1 := fun u => by unfold tailF; linarith [cdf_nonneg μ u]
  have h3 : Antitone (tailF μ) := fun a b hab => by unfold tailF; linarith [(cdf μ).mono hab]
  exact ⟨h1, h2, h3, h3.measurable⟩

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


private lemma ae_nonneg_of (μ : Measure ℝ) (hμ : μ (Iio 0) = 0) : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hμ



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



private lemma ceVal_zero (μ : Measure ℝ) (n : ℕ) : ceVal μ n 0 = 0 := by
  cases n <;> simp [ceVal]

/-- `R(s) ≤ R(q) ≤ R(s) + (s − q) F̄(q)` for `q ≤ s`. -/
private lemma R_between (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {q s : ℝ} (hqs : q ≤ s) :
    (∫ v in Ioi s, tailF μ v) ≤ ∫ v in Ioi q, tailF μ v ∧
      (∫ v in Ioi q, tailF μ v) ≤ (∫ v in Ioi s, tailF μ v) + (s - q) * tailF μ q := by
  obtain ⟨h0, h1, hanti, hmeas⟩ := tailF_facts μ
  have hsplit : ∫ v in Ioi q, tailF μ v =
      (∫ v in Ioc q s, tailF μ v) + ∫ v in Ioi s, tailF μ v := by
    rw [← Ioc_union_Ioi_eq_Ioi hqs]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint _).mono_set Ioc_subset_Ioi_self) (hint _)
  have hA : 0 ≤ ∫ v in Ioc q s, tailF μ v := setIntegral_nonneg measurableSet_Ioc (fun v _ => h0 v)
  have hB : ∫ v in Ioc q s, tailF μ v ≤ (s - q) * tailF μ q := by
    calc ∫ v in Ioc q s, tailF μ v ≤ ∫ v in Ioc q s, tailF μ q :=
          setIntegral_mono_on ((hint _).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            (fun v hv => hanti hv.1.le)
      _ = (s - q) * tailF μ q := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hqs, smul_eq_mul]
  constructor <;> linarith

/-- Two-sided bounds for the CE value at `γ`-free level: with `s = U(n)` and `R = ∫_s^∞ F̄`,
`R h(t,j) ≤ V^ce(t,j) ≤ j s + R h(t,j)` for `j ≤ t ≤ n`, where `h(t,j) = j(t+1)/(j+1)`. -/
private lemma ce_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    {n : ℕ} (hn : 1 < n) :
    ∀ t : ℕ, t ≤ n → ∀ j : ℕ, j ≤ t →
      (∫ v in Ioi (U μ n), tailF μ v) * ((j : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) + 1)) ≤ ceVal μ t j ∧
      ceVal μ t j ≤ (j : ℝ) * U μ n +
        (∫ v in Ioi (U μ n), tailF μ v) * ((j : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) + 1)) := by
  obtain ⟨h0, h1, hanti, hmeas⟩ := tailF_facts μ
  have hint := tail_integrable_of_mean μ hmean
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpn0 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn0]; exact hn1
  have hpn1 : 1 - 1 / (n : ℝ) < 1 := by have : 0 < 1 / (n : ℝ) := by positivity
                                        linarith
  have hs0 : 0 ≤ U μ n := quantile_nonneg μ hμ hpn0 hpn1
  set s := U μ n with hs
  set R := ∫ v in Ioi s, tailF μ v with hR
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi (fun v _ => h0 v)
  have hae := ae_nonneg_of μ hμ
  -- `E X = R(0)` and the bounds `R ≤ E X ≤ s + R`
  have hEX : ∫ x, x ∂μ = ∫ v in Ioi 0, tailF μ v := by
    rw [← posPart_integral_eq_tail μ hmean 0]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have hEX1 := R_between μ hint hs0
  rw [← hEX] at hEX1
  have h0s : tailF μ 0 ≤ 1 := h1 0
  intro t
  induction t with
  | zero =>
    intro _ j hj
    have : j = 0 := by omega
    subst this
    simp [ceVal]
  | succ t ih =>
    intro htn j hj
    cases j with
    | zero => simp [ceVal_zero]
    | succ j' =>
      rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · -- `t = 0`, `j' = 0`: `V(1,1) = E X`
        subst ht0
        have hj' : j' = 0 := by omega
        subst hj'
        have hv : ceVal μ (0 + 1) (0 + 1) = ∫ x, x ∂μ := by simp [ceVal]
        rw [hv]
        push_cast
        have e : (1 : ℝ) * (1 + 1) / (1 + 1) = 1 := by norm_num
        rw [e, mul_one, one_mul]
        have hts : (s - 0) * tailF μ 0 ≤ s := by
          rw [sub_zero]; exact mul_le_of_le_one_right hs0 h0s
        constructor
        · linarith [hEX1.1]
        · linarith [hEX1.2]
      · have h66 := lemma_6_6 μ hμ hcont hmean (t + 1) (j' + 1) (by omega) (by omega) hj
        rw [show t + 1 - 1 = t by omega, show j' + 1 - 1 = j' by omega] at h66
        set qq := (if j' + 1 < t + 1 then
          ResAllocGaps.quantile μ (1 - ((j' + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) else 0) with hqq
        have hT1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
                                               linarith
        have hJ1 : (1 : ℝ) ≤ (j' : ℝ) + 1 := by have : (0 : ℝ) ≤ j' := Nat.cast_nonneg j'
                                                linarith
        have hJT : (j' : ℝ) + 1 ≤ (t : ℝ) + 1 := by exact_mod_cast hj
        have htn' : (t : ℝ) + 1 ≤ n := by exact_mod_cast htn
        -- facts about the threshold
        have hq : 0 ≤ qq ∧ qq ≤ s ∧ tailF μ qq ≤ ((j' : ℝ) + 1) / ((t : ℝ) + 1) := by
          rw [hqq]
          split_ifs with hlt
          · push_cast
            have hlt' : (j' : ℝ) + 1 < (t : ℝ) + 1 := by exact_mod_cast hlt
            have hp0 : 0 < 1 - ((j' : ℝ) + 1) / ((t : ℝ) + 1) := by
              rw [sub_pos, div_lt_one (by positivity)]; exact hlt'
            have hp1 : 1 - ((j' : ℝ) + 1) / ((t : ℝ) + 1) < 1 := by
              have : 0 < ((j' : ℝ) + 1) / ((t : ℝ) + 1) := by positivity
              linarith
            refine ⟨quantile_nonneg μ hμ hp0 hp1, ?_, ?_⟩
            · rw [hs]
              unfold U
              refine quantile_mono μ hp0 hpn1 ?_
              have : 1 / (n : ℝ) ≤ ((j' : ℝ) + 1) / ((t : ℝ) + 1) := by
                rw [div_le_div_iff₀ hn0 (by positivity)]
                nlinarith
              linarith
            · have := (quantile_le_iff μ hp0 hp1 _).mp le_rfl
              unfold tailF
              linarith
          · refine ⟨le_rfl, hs0, ?_⟩
            have : ((j' : ℝ) + 1) / ((t : ℝ) + 1) = 1 := by
              have : j' + 1 = t + 1 := by omega
              rw [div_eq_one_iff_eq (by positivity)]
              exact_mod_cast this
            rw [this]; exact h1 0
        obtain ⟨hq0, hqs, hqt⟩ := hq
        obtain ⟨hRq1, hRq2⟩ := R_between μ hint hqs
        push_cast at h66 ⊢
        set a := ((j' : ℝ) + 1) / ((t : ℝ) + 1) with ha
        have ha0 : 0 ≤ a := by positivity
        have ha1 : 0 ≤ 1 - a := by rw [sub_nonneg, div_le_one (by positivity)]; exact hJT
        -- induction hypotheses
        have hA := ih (by omega) j' (by omega)
        have hB : (1 - a) * (R * (((j' : ℝ) + 1) * ((t : ℝ) + 1) / ((j' : ℝ) + 1 + 1))) ≤
              (1 - a) * ceVal μ t (j' + 1) ∧
            (1 - a) * ceVal μ t (j' + 1) ≤ (1 - a) * (((j' : ℝ) + 1) * s +
              R * (((j' : ℝ) + 1) * ((t : ℝ) + 1) / ((j' : ℝ) + 1 + 1))) := by
          by_cases hjt : j' + 1 ≤ t
          · have := ih (by omega) (j' + 1) hjt
            push_cast at this
            exact ⟨mul_le_mul_of_nonneg_left this.1 ha1, mul_le_mul_of_nonneg_left this.2 ha1⟩
          · have : a = 1 := by
              rw [ha, div_eq_one_iff_eq (by positivity)]
              have : j' + 1 = t + 1 := by omega
              exact_mod_cast this
            rw [this, sub_self, zero_mul, zero_mul, zero_mul]
            exact ⟨le_rfl, le_rfl⟩
        have hid : a * ((j' : ℝ) * ((t : ℝ) + 1) / ((j' : ℝ) + 1)) + 1 +
            (1 - a) * (((j' : ℝ) + 1) * ((t : ℝ) + 1) / ((j' : ℝ) + 1 + 1)) =
            ((j' : ℝ) + 1) * ((t : ℝ) + 1 + 1) / ((j' : ℝ) + 1 + 1) := by
          rw [ha]; field_simp; ring
        have e1 := mul_le_mul_of_nonneg_left hA.1 ha0
        have e2 := mul_le_mul_of_nonneg_left hA.2 ha0
        have hqa : 0 ≤ qq * a := mul_nonneg hq0 ha0
        have hRq3 : (∫ v in Ioi qq, tailF μ v) + qq * a ≤ R + s * a := by
          have := mul_le_mul_of_nonneg_left hqt (show 0 ≤ s - qq by linarith)
          nlinarith
        rw [h66]
        have hid1 : R * (((j' : ℝ) + 1) * ((t : ℝ) + 1 + 1) / ((j' : ℝ) + 1 + 1)) =
            a * (R * ((j' : ℝ) * ((t : ℝ) + 1) / ((j' : ℝ) + 1))) + R +
              (1 - a) * (R * (((j' : ℝ) + 1) * ((t : ℝ) + 1) / ((j' : ℝ) + 1 + 1))) := by
          rw [← hid]; ring
        have hid2 : ((j' : ℝ) + 1) * s +
            R * (((j' : ℝ) + 1) * ((t : ℝ) + 1 + 1) / ((j' : ℝ) + 1 + 1)) =
            a * ((j' : ℝ) * s + R * ((j' : ℝ) * ((t : ℝ) + 1) / ((j' : ℝ) + 1))) + R + s * a +
              (1 - a) * (((j' : ℝ) + 1) * s +
                R * (((j' : ℝ) + 1) * ((t : ℝ) + 1) / ((j' : ℝ) + 1 + 1))) := by
          rw [hid1]; ring
        constructor
        · rw [hid1]; linarith [e1, hB.1, hRq1, hqa]
        · rw [hid2]; linarith [e2, hB.2, hRq3]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
      (nhds ((k : ℝ) / ((k : ℝ) + 1))) := by
  obtain ⟨ht0, ht1, hanti, hmeas⟩ := tailF_facts μ
  obtain ⟨hpos, -⟩ := frechet_tail_regVar μ 1 one_pos hD
  have hU := U_tendsto_atTop_of_pos μ 1 one_pos hD
  have hint := tail_integrable_of_mean μ hmean
  have hUL := gamma_one_U_negligible μ hmean hD
  have hPL := gamma_one_prophet μ hμ hmean hD k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hRpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u := by
    filter_upwards [hU.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hUn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hR : 0 < ∫ u in Ioi (U μ n), tailF μ u := by
      have h1 : ∫ u in Ioi (U μ n), tailF μ u ≥ ∫ u in Ioc (U μ n) (U μ n + 1), tailF μ u :=
        setIntegral_mono_set (hint _) (Eventually.of_forall fun y => ht0 y)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have h2 := setIntegral_ge_of_const_le_real (μ := volume)
        (s := Ioc (U μ n) (U μ n + 1)) (c := tailF μ (U μ n + 1))
        (f := tailF μ) measurableSet_Ioc measure_Ioc_lt_top.ne
        (fun u hu => hanti hu.2) ((hint _).mono_set Ioc_subset_Ioi_self)
      rw [Real.volume_real_Ioc_of_le (by linarith)] at h2
      have := hpos (U μ n + 1)
      nlinarith
    positivity
  -- the deterministic factor `h(n,k)/n = k(n+1)/((k+1)n) → k/(k+1)`
  have hfac : Tendsto (fun n : ℕ => (k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1) / n) atTop
      (nhds ((k : ℝ) / ((k : ℝ) + 1))) := by
    have h1 : Tendsto (fun n : ℕ => (k : ℝ) / ((k : ℝ) + 1) * (1 + 1 / (n : ℝ))) atTop
        (nhds ((k : ℝ) / ((k : ℝ) + 1) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    rw [add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hupper : Tendsto (fun n : ℕ => (k : ℝ) * (U μ n / ((n : ℝ) *
      ∫ u in Ioi (U μ n), tailF μ u)) + (k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1) / n) atTop
      (nhds ((k : ℝ) / ((k : ℝ) + 1))) := by
    have := (hUL.const_mul (k : ℝ)).add hfac
    rwa [mul_zero, zero_add] at this
  have hVL : Tendsto (fun n : ℕ => ceVal μ n k / ((n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u))
      atTop (nhds ((k : ℝ) / ((k : ℝ) + 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfac hupper ?_ ?_
    · filter_upwards [hRpos, eventually_ge_atTop k, eventually_gt_atTop 1] with n hL hkn hn1
      have hb := (ce_bounds μ hμ hcont hmean hn1 n le_rfl k hkn).1
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [le_div_iff₀ hL]
      calc (k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1) / n *
            ((n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u) =
          (∫ u in Ioi (U μ n), tailF μ u) * ((k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
            field_simp
        _ ≤ ceVal μ n k := hb
    · filter_upwards [hRpos, eventually_ge_atTop k, eventually_gt_atTop 1] with n hL hkn hn1
      have hb := (ce_bounds μ hμ hcont hmean hn1 n le_rfl k hkn).2
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hRp : 0 < ∫ u in Ioi (U μ n), tailF μ u := pos_of_mul_pos_right hL hn'.le
      rw [div_le_iff₀ hL]
      calc ceVal μ n k ≤ (k : ℝ) * U μ n +
            (∫ u in Ioi (U μ n), tailF μ u) * ((k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1)) := hb
        _ = ((k : ℝ) * (U μ n / ((n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u)) +
            (k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1) / n) *
            ((n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u) := by
            field_simp
  have := hVL.div hPL one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [hRpos] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _
