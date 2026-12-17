-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_quantile_regVar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:16:55.196662+00:00
-- url     : https://prove2.me/submissions/2166512e-41b3-41c9-8384-181d6a8b8f3d

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_1d.hex_0c.Thm_MultiunitProphetEVT_quantile_ERV

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

/-- Galois connection of the quantile at a level `p ∈ (0,1)`. -/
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

/-- `U` is monotone on `(1, ∞)`. -/
private lemma U_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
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

/-- The limit function `D_γ(y)`. -/
private noncomputable def Dg (γ y : ℝ) : ℝ := if γ = 0 then Real.log y else (y ^ γ - 1) / γ


section ERVtheory
variable {Uf a : ℝ → ℝ} {γ : ℝ}

/-- An abstract ERV hypothesis. -/
private def IsERV (Uf a : ℝ → ℝ) (γ : ℝ) : Prop :=
  (∀ t, 0 < a t) ∧ ∀ y : ℝ, 0 < y →
    Tendsto (fun t : ℝ => (Uf (t * y) - Uf t) / a t) atTop (nhds (Dg γ y))

private lemma Dg_two_pos (γ : ℝ) : 0 < Dg γ 2 := by
  unfold Dg
  split_ifs with h
  · exact Real.log_pos (by norm_num)
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · apply div_pos_of_neg_of_neg _ hneg
      rw [sub_neg]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    · apply div_pos _ hpos
      rw [sub_pos]; exact Real.one_lt_rpow (by norm_num) hpos

/-- The auxiliary function `a` is regularly varying with index `γ`. -/
private lemma ERV.a_ratio (h : IsERV Uf a γ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => a (t * x) / a t) atTop (nhds (x ^ γ)) := by
  obtain ⟨ha, hU⟩ := h
  have h1 := hU (x * 2) (by positivity)
  have h2 := hU x hx
  have h3 := (hU 2 two_pos).comp (tendsto_id.atTop_mul_const hx)
  have hlim : Tendsto (fun t : ℝ => ((Uf (t * (x * 2)) - Uf t) / a t - (Uf (t * x) - Uf t) / a t) /
      ((Uf (t * x * 2) - Uf (t * x)) / a (t * x))) atTop
      (nhds ((Dg γ (x * 2) - Dg γ x) / Dg γ 2)) :=
    (h1.sub h2).div h3 (Dg_two_pos γ).ne'
  have hval : (Dg γ (x * 2) - Dg γ x) / Dg γ 2 = x ^ γ := by
    have h2pos := Dg_two_pos γ
    unfold Dg at h2pos ⊢
    split_ifs with hγ
    · subst hγ
      rw [Real.log_mul hx.ne' two_ne_zero, Real.rpow_zero]
      have : Real.log 2 ≠ 0 := by simp at h2pos ⊢; linarith
      field_simp; ring
    · simp only [hγ, if_false] at h2pos
      rw [Real.mul_rpow hx.le zero_le_two]
      have hne : (2 : ℝ) ^ γ - 1 ≠ 0 := by
        intro h0; rw [h0, zero_div] at h2pos; exact lt_irrefl _ h2pos
      field_simp
      ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [h3.eventually (lt_mem_nhds (Dg_two_pos γ))] with t ht
  simp only [Function.comp, id] at ht
  have hne : Uf (t * x * 2) - Uf (t * x) ≠ 0 := by
    intro h0; rw [h0, zero_div] at ht; exact lt_irrefl _ ht
  have hat := ha t
  have hatx := ha (t * x)
  rw [show t * (x * 2) = t * x * 2 by ring]
  field_simp
  ring

end ERVtheory

/-- Iterating a dyadic contraction inequality. -/
private lemma dyadic_contraction (W : ℝ → ℝ) (L q η B t0 : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (hη : 0 ≤ η)
    (ht0 : 0 < t0)
    (hrec : ∀ t, t0 ≤ t → |W (2 * t) - L| ≤ q * |W t - L| + η)
    (hB : ∀ s ∈ Icc t0 (2 * t0), |W s - L| ≤ B) :
    ∀ m : ℕ, ∀ s ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0), |W s - L| ≤ q ^ m * B + η / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  intro m
  induction m with
  | zero =>
    intro s hs
    simp only [pow_zero, one_mul, zero_add, pow_one] at hs ⊢
    have := hB s hs
    have : 0 ≤ η / (1 - q) := div_nonneg hη h1q.le
    linarith
  | succ m ih =>
    intro s hs
    have hs2 : s / 2 ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0) := by
      obtain ⟨h1, h2⟩ := hs
      constructor
      · rw [le_div_iff₀ two_pos]; rw [pow_succ] at h1; linarith
      · rw [div_le_iff₀ two_pos]; rw [pow_succ] at h2; linarith
    have hge : t0 ≤ s / 2 := by
      have := hs2.1
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    have := hrec (s / 2) hge
    rw [show 2 * (s / 2) = s by ring] at this
    have hih := ih (s / 2) hs2
    calc |W s - L| ≤ q * |W (s / 2) - L| + η := this
      _ ≤ q * (q ^ m * B + η / (1 - q)) + η := by gcongr
      _ = q ^ (m + 1) * B + η / (1 - q) := by field_simp; ring

/-- From a dyadic contraction for all large `t` with uniformly small error, convergence. -/
private lemma tendsto_of_dyadic (W : ℝ → ℝ) (L q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1)
    (hrec : ∀ η > 0, ∀ᶠ t in atTop, |W (2 * t) - L| ≤ q * |W t - L| + η)
    (hblock : ∀ᶠ t0 in atTop, ∃ B, ∀ s ∈ Icc t0 (2 * t0), |W s - L| ≤ B) :
    Tendsto W atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := by linarith
  set η := ε * (1 - q) / 4 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hrec η hηpos)
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp hblock
  set t0 := max (max T1 T2) 1 with ht0
  have ht0pos : 0 < t0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨B, hB⟩ := hT2 t0 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB t0 ⟨le_rfl, by linarith⟩)
  have hcon := dyadic_contraction W L q η B t0 hq0 hq hηpos.le ht0pos
    (fun t ht => hT1 t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)) hB
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / (B + 1) by positivity) hq
  refine ⟨2 ^ m0 * t0, fun t ht => ?_⟩
  have ht1 : 1 ≤ t / t0 := by
    rw [le_div_iff₀ ht0pos, one_mul]
    have : (1 : ℝ) ≤ 2 ^ m0 := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ht1 (show (1 : ℝ) < 2 by norm_num)
  have hmem : t ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0) := by
    constructor
    · rw [le_div_iff₀ ht0pos] at hm1; linarith
    · rw [div_lt_iff₀ ht0pos] at hm2; linarith
  have hmm : m0 ≤ m := by
    by_contra hc
    push Not at hc
    have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hc
    rw [div_lt_iff₀ ht0pos] at hm2
    nlinarith
  have hbound := hcon m t hmem
  rw [Real.dist_eq]
  have hqm : q ^ m ≤ q ^ m0 := pow_le_pow_of_le_one hq0 hq.le hmm
  have hqB : q ^ m * B ≤ ε / 2 / (B + 1) * B := by
    calc q ^ m * B ≤ q ^ m0 * B := by gcongr
      _ ≤ ε / 2 / (B + 1) * B := by gcongr
  have : ε / 2 / (B + 1) * B < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hηq : η / (1 - q) = ε / 4 := by rw [hη]; field_simp
  linarith

private lemma Dg_four_pos (γ : ℝ) : 0 < Dg γ 4 := by
  unfold Dg
  split_ifs with h
  · exact Real.log_pos (by norm_num)
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · apply div_pos_of_neg_of_neg _ hneg
      rw [sub_neg]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    · apply div_pos _ hpos
      rw [sub_pos]; exact Real.one_lt_rpow (by norm_num) hpos

/-- On a dyadic block far out, `|U|/a` is bounded. -/
private lemma ERV.block {Uf a : ℝ → ℝ} {γ : ℝ} (hmono : ∀ s t : ℝ, 1 < s → s ≤ t → Uf s ≤ Uf t)
    (h : IsERV Uf a γ) :
    ∀ᶠ t0 in atTop, ∃ B, ∀ s ∈ Icc t0 (2 * t0), |Uf s| / a s ≤ B := by
  obtain ⟨ha, hU⟩ := h
  have h4 := (hU 4 (by norm_num)).eventually (gt_mem_nhds (show Dg γ 4 < Dg γ 4 + 1 by linarith))
  have h2 := (hU 2 two_pos).eventually (lt_mem_nhds (Dg_two_pos γ))
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp h4
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
  filter_upwards [eventually_ge_atTop (max (max T4 T2) 2)] with t0 ht0
  have hT4' : T4 ≤ t0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht0
  have hT2' : T2 ≤ t0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht0
  have ht02 : 2 ≤ t0 := le_trans (le_max_right _ _) ht0
  -- δ0 = U(4 t0) - U(2 t0) > 0
  have hδ0 : 0 < Uf (4 * t0) - Uf (2 * t0) := by
    have := hT2 (2 * t0) (by linarith)
    rw [show 2 * t0 * 2 = 4 * t0 by ring] at this
    exact (div_pos_iff_of_pos_right (ha _)).mp this
  set K := Dg γ 4 + 1 with hK
  have hKpos : 0 < K := by have := Dg_four_pos γ; linarith
  refine ⟨(|Uf t0| + |Uf (2 * t0)|) * K / (Uf (4 * t0) - Uf (2 * t0)), fun s hs => ?_⟩
  obtain ⟨hs1, hs2⟩ := hs
  have hs1' : 1 < s := by linarith
  -- lower bound on a s
  have has : (Uf (4 * t0) - Uf (2 * t0)) / K ≤ a s := by
    have h4s := hT4 s (by linarith)
    have hm1 : Uf (4 * t0) ≤ Uf (s * 4) := hmono _ _ (by linarith) (by linarith)
    have hm2 : Uf s ≤ Uf (2 * t0) := hmono _ _ hs1' hs2
    rw [div_lt_iff₀ (ha s)] at h4s
    rw [div_le_iff₀ hKpos]
    linarith
  have hUs : |Uf s| ≤ |Uf t0| + |Uf (2 * t0)| := by
    have hm1 : Uf t0 ≤ Uf s := hmono _ _ (by linarith) hs1
    have hm2 : Uf s ≤ Uf (2 * t0) := hmono _ _ hs1' hs2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Uf t0), abs_nonneg (Uf (2 * t0))]
    · linarith [le_abs_self (Uf (2 * t0)), abs_nonneg (Uf t0)]
  have hapos := ha s
  have hδK : 0 < (Uf (4 * t0) - Uf (2 * t0)) / K := div_pos hδ0 hKpos
  calc |Uf s| / a s ≤ (|Uf t0| + |Uf (2 * t0)|) / ((Uf (4 * t0) - Uf (2 * t0)) / K) :=
        div_le_div₀ (by positivity) hUs hδK has
    _ = (|Uf t0| + |Uf (2 * t0)|) * K / (Uf (4 * t0) - Uf (2 * t0)) := by
        field_simp

/-- Fréchet case: `U(t)/a(t) → 1/γ`. -/
private lemma ERV.frechet {Uf a : ℝ → ℝ} {γ : ℝ} (hmono : ∀ s t : ℝ, 1 < s → s ≤ t → Uf s ≤ Uf t)
    (h : IsERV Uf a γ) (hγ : 0 < γ) :
    Tendsto (fun t => Uf t / a t) atTop (nhds (1 / γ)) := by
  have ha := h.1
  set θ : ℝ := (2 : ℝ) ^ (-γ) with hθ
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hθ0 : 0 < θ := by positivity
  set q := (1 + θ) / 2 with hq
  have hr : Tendsto (fun t : ℝ => a t / a (t * 2)) atTop (nhds θ) := by
    have := (ERV.a_ratio h two_pos).inv₀ (by positivity)
    rw [hθ, Real.rpow_neg zero_le_two]
    refine this.congr (fun t => ?_)
    rw [inv_div]
  have he := h.2 2 two_pos
  have hD2 : Dg γ 2 = ((2 : ℝ) ^ γ - 1) / γ := by unfold Dg; simp [hγ.ne']
  have hg : Tendsto (fun t : ℝ => (1 / γ + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) - 1 / γ)
      atTop (nhds 0) := by
    have := ((tendsto_const_nhds (x := 1 / γ)).add he).mul hr |>.sub_const (1 / γ)
    convert this using 2
    rw [hD2, hθ, Real.rpow_neg zero_le_two]
    have : (0 : ℝ) < 2 ^ γ := by positivity
    field_simp; ring
  apply tendsto_of_dyadic _ (1 / γ) q (by positivity) (by rw [hq]; linarith)
  · intro η hη
    filter_upwards [hr.eventually (gt_mem_nhds (show θ < q by rw [hq]; linarith)),
      (hg.eventually (Metric.ball_mem_nhds 0 hη))] with t hrt hgt
    rw [Real.dist_eq, sub_zero] at hgt
    have hat := ha t
    have hat2 := ha (t * 2)
    have hid : Uf (2 * t) / a (2 * t) - 1 / γ =
        a t / a (t * 2) * (Uf t / a t - 1 / γ) +
          ((1 / γ + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) - 1 / γ) := by
      rw [show 2 * t = t * 2 by ring]
      field_simp; ring
    rw [hid]
    have hr0 : 0 ≤ a t / a (t * 2) := by positivity
    calc |a t / a (t * 2) * (Uf t / a t - 1 / γ) +
          ((1 / γ + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) - 1 / γ)|
        ≤ |a t / a (t * 2) * (Uf t / a t - 1 / γ)| +
          |(1 / γ + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) - 1 / γ| := abs_add_le _ _
      _ ≤ q * |Uf t / a t - 1 / γ| + η := by
          rw [abs_mul, abs_of_nonneg hr0]
          gcongr
  · filter_upwards [ERV.block hmono h] with t0 ht0
    obtain ⟨B, hB⟩ := ht0
    refine ⟨B + |1 / γ|, fun s hs => ?_⟩
    have := hB s hs
    calc |Uf s / a s - 1 / γ| ≤ |Uf s / a s| + |1 / γ| := abs_sub _ _
      _ ≤ B + |1 / γ| := by
          rw [abs_div, abs_of_pos (ha s)]; linarith

/-- Fréchet case: `U ∈ RV_γ` and `U → ∞`. -/
private lemma ERV.frechet_regVar {Uf a : ℝ → ℝ} {γ : ℝ}
    (hmono : ∀ s t : ℝ, 1 < s → s ≤ t → Uf s ≤ Uf t)
    (h : IsERV Uf a γ) (hγ : 0 < γ) :
    Tendsto Uf atTop atTop ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun t => Uf (c * t) / Uf t) atTop (nhds (c ^ γ)) := by
  have ha := h.1
  have hW := ERV.frechet hmono h hγ
  have hpos : ∀ᶠ t in atTop, 0 < Uf t := by
    filter_upwards [hW.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / γ by positivity))] with t ht
    exact (div_pos_iff_of_pos_right (ha t)).mp ht
  have hrv : ∀ c : ℝ, 0 < c → Tendsto (fun t => Uf (c * t) / Uf t) atTop (nhds (c ^ γ)) := by
    intro c hc
    have h1 := hW.comp (tendsto_id.const_mul_atTop hc)
    have h2 := ERV.a_ratio h hc
    have h3 := hW.inv₀ (by positivity)
    have := (h1.mul h2).mul h3
    rw [show 1 / γ * c ^ γ * (1 / γ)⁻¹ = c ^ γ by field_simp] at this
    refine this.congr' ?_
    filter_upwards [hpos] with t ht
    simp only [Function.comp, id, Pi.inv_apply]
    have := ha (c * t); have := ha t
    rw [show t * c = c * t by ring]
    field_simp
  refine ⟨?_, hrv⟩
  -- U(2t) ≥ ρ' U(t) eventually, with ρ' > 1
  set ρ' : ℝ := ((2 : ℝ) ^ γ + 1) / 2 with hρ'
  have h2γ : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  have hρ'1 : 1 < ρ' := by rw [hρ']; linarith
  have hev := (hrv 2 two_pos).eventually (lt_mem_nhds (show ρ' < 2 ^ γ by rw [hρ']; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and hpos)
  set t0 := max T 2 with ht0
  have hT0 : T ≤ t0 := le_max_left _ _
  have hgrow : ∀ m : ℕ, ρ' ^ m * Uf t0 ≤ Uf (2 ^ m * t0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hge : T ≤ 2 ^ m * t0 := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        have : 0 ≤ t0 := by linarith [le_max_right T 2]
        nlinarith
      obtain ⟨h1, h2⟩ := hT _ hge
      rw [lt_div_iff₀ h2] at h1
      rw [pow_succ, pow_succ, show 2 ^ m * 2 * t0 = 2 * (2 ^ m * t0) by ring]
      have : 0 ≤ ρ' := by linarith
      nlinarith
  have hU0 : 0 < Uf t0 := (hT t0 hT0).2
  rw [tendsto_atTop]
  intro M
  have hpow : Tendsto (fun m : ℕ => ρ' ^ m * Uf t0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ'1).atTop_mul_const hU0
  obtain ⟨m, hm⟩ := (hpow.eventually (eventually_ge_atTop M)).exists
  filter_upwards [eventually_ge_atTop (2 ^ m * t0)] with t ht
  have h1 : 1 < 2 ^ m * t0 := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have : 2 ≤ t0 := le_max_right _ _
    nlinarith
  exact le_trans hm (le_trans (hgrow m) (hmono _ _ h1 ht))

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun t : ℝ => U μ t) atTop atTop ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => U μ (c * t) / U μ t) atTop (nhds (c ^ γ)) := by
  obtain ⟨a, ha, hU⟩ := quantile_ERV μ γ hD
  have h : IsERV (U μ) a γ := ⟨ha, hU⟩
  exact ERV.frechet_regVar (fun s t hs hst => U_mono μ hs hst) h hγ
