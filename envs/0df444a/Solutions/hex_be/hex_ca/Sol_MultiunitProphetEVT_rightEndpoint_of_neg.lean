-- Prove2me | solution 1 for MultiunitProphetEVT.rightEndpoint_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:13:54.558033+00:00
-- url     : https://prove2.me/submissions/66d1677e-fc6a-428a-80dc-e1024631cbbf

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_1d.hex_0c.Thm_MultiunitProphetEVT_quantile_ERV
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos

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


/-- Weibull case: `U` is bounded above on `(1, ∞)`. -/
private lemma ERV.weibull_bdd {Uf a : ℝ → ℝ} {γ : ℝ}
    (hmono : ∀ s t : ℝ, 1 < s → s ≤ t → Uf s ≤ Uf t)
    (h : IsERV Uf a γ) (hγ : γ < 0) : ∃ B, ∀ t : ℝ, 1 < t → Uf t ≤ B := by
  have ha := h.1
  set ρ : ℝ := (2 : ℝ) ^ γ with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hγ
  set q := (1 + ρ) / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have hρ0 : 0 < ρ := by positivity
  set C := Dg γ 2 + 1 with hC
  have hCpos : 0 < C := by have := Dg_two_pos γ; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((ERV.a_ratio h two_pos).eventually (gt_mem_nhds (show ρ < q by rw [hq]; linarith))).and
      ((h.2 2 two_pos).eventually (gt_mem_nhds (show Dg γ 2 < C by rw [hC]; linarith))))
  set t0 := max T 2 with ht0
  have ht02 : 2 ≤ t0 := le_max_right _ _
  have h1q : 0 < 1 - q := by linarith
  -- potential Φ_m = U(2^m t0) + C a(2^m t0)/(1-q) is nonincreasing
  have hpot : ∀ m : ℕ, Uf (2 ^ m * t0) + C * a (2 ^ m * t0) / (1 - q) ≤
      Uf t0 + C * a t0 / (1 - q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hge : T ≤ 2 ^ m * t0 := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith [le_max_left T 2]
      obtain ⟨hr, he⟩ := hT _ hge
      have hat := ha (2 ^ m * t0)
      rw [div_lt_iff₀ hat] at hr he
      rw [pow_succ, show 2 ^ m * 2 * t0 = 2 ^ m * t0 * 2 by ring]
      have : C * a (2 ^ m * t0 * 2) / (1 - q) ≤ C * (q * a (2 ^ m * t0)) / (1 - q) := by
        gcongr
      have hid : Uf (2 ^ m * t0) + C * a (2 ^ m * t0) + C * (q * a (2 ^ m * t0)) / (1 - q) =
          Uf (2 ^ m * t0) + C * a (2 ^ m * t0) / (1 - q) := by
        field_simp; ring
      linarith
  refine ⟨Uf t0 + C * a t0 / (1 - q), fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / t0) (show (1 : ℝ) < 2 by norm_num)
  have ht0pos : 0 < t0 := by linarith
  rw [div_lt_iff₀ ht0pos] at hm
  have h1 := hpot m
  have h2 : 0 ≤ C * a (2 ^ m * t0) / (1 - q) := by have := ha (2 ^ m * t0); positivity
  rcases le_or_gt t t0 with htt | htt
  · have : Uf t ≤ Uf t0 := hmono _ _ ht htt
    have : 0 ≤ C * a t0 / (1 - q) := by have := ha t0; positivity
    linarith
  · have : Uf t ≤ Uf (2 ^ m * t0) := hmono _ _ ht hm.le
    linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ xs : ℝ, 0 < xs ∧ IsRightEndpoint μ xs ∧
      Tendsto (fun n : ℕ => U μ n) atTop (nhds xs) := by
  obtain ⟨a, ha, hU⟩ := quantile_ERV μ γ hD
  have h : IsERV (U μ) a γ := ⟨ha, hU⟩
  have hmono : ∀ s t : ℝ, 1 < s → s ≤ t → U μ s ≤ U μ t := fun s t hs hst => U_mono μ hs hst
  obtain ⟨B, hB⟩ := ERV.weibull_bdd hmono h hγ
  set u : ℕ → ℝ := fun n => U μ ((n : ℝ) + 2) with hu
  have hum : Monotone u := by
    intro m n hmn
    simp only [hu]
    have := Nat.cast_nonneg (α := ℝ) m
    apply hmono _ _ (by linarith) (by exact_mod_cast (show m + 2 ≤ n + 2 by omega))
  have hbdd : BddAbove (range u) := ⟨B, by
    rintro _ ⟨n, rfl⟩; have := Nat.cast_nonneg (α := ℝ) n; exact hB _ (by linarith)⟩
  set xs := ⨆ n, u n with hxs
  have hlim : Tendsto u atTop (nhds xs) := tendsto_atTop_ciSup hum hbdd
  have hlimN : Tendsto (fun n : ℕ => U μ n) atTop (nhds xs) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    refine hlim.congr (fun n => ?_)
    simp [hu]
  have hle : ∀ n : ℕ, 2 ≤ n → U μ n ≤ xs := by
    intro n hn
    have := le_ciSup hbdd (n - 2)
    simp only [hu] at this
    rwa [show ((n - 2 : ℕ) : ℝ) + 2 = n by
      rw [Nat.cast_sub hn]; push_cast; ring] at this
  refine ⟨xs, ?_, ⟨?_, ?_⟩, hlimN⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (U_eventually_pos μ hμ γ hD)
    exact lt_of_lt_of_le (hN (N + 2) (by omega)) (hle _ (by omega))
  · -- F(x*) = 1
    apply le_antisymm (cdf_le_one μ xs)
    have hF : ∀ n : ℕ, 2 ≤ n → 1 - 1 / (n : ℝ) ≤ cdf μ xs := by
      intro n hn
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hp0 : 0 < 1 - 1 / (n : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hp1 : 1 - 1 / (n : ℝ) < 1 := by
        have : 0 < 1 / (n : ℝ) := by positivity
        linarith
      exact (quantile_le_iff μ hp0 hp1 xs).mp (hle n hn)
    have hl : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (nhds 1) := by
      have := tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 : ℝ)
      simpa using this
    exact le_of_tendsto hl (eventually_atTop.mpr ⟨2, hF⟩)
  · -- F(x) < 1 below x*
    intro x hx
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hx
    simp only [hu] at hn
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hp0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hn2
    have hp1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have : ¬ (1 - 1 / ((n : ℝ) + 2) ≤ cdf μ x) := by
      rw [← quantile_le_iff μ hp0 hp1 x]
      exact not_le.mpr hn
    push Not at this
    linarith
