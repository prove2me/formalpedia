-- Prove2me | solution 1 for MultiunitProphetEVT.weibull_tail_regVar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:44.531786+00:00
-- url     : https://prove2.me/submissions/2bd7db77-75ca-44b5-8438-6507fa780b47

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_08.hex_b3.Thm_MultiunitProphetEVT_weibull_endpoint_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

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


private lemma U_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] {x ε : ℝ} (hε : 0 < ε)
    (hF0 : 0 < cdf μ x) (hF1 : cdf μ x < 1) :
    U μ (1 / tailF μ x) ≤ x ∧ x < U μ ((1 + ε) * (1 / tailF μ x)) := by
  have hT : 0 < tailF μ x := by unfold tailF; linarith
  have hT1 : tailF μ x < 1 := by unfold tailF; linarith
  constructor
  · unfold U
    rw [one_div_one_div, quantile_le_iff μ (by unfold tailF; linarith) (by unfold tailF; linarith)]
    unfold tailF; linarith
  · unfold U
    have hp : 1 - 1 / ((1 + ε) * (1 / tailF μ x)) = 1 - tailF μ x / (1 + ε) := by
      field_simp
    rw [hp]
    have hlt : cdf μ x < 1 - tailF μ x / (1 + ε) := by
      have : tailF μ x / (1 + ε) < tailF μ x := div_lt_self hT (by linarith)
      unfold tailF at this ⊢; linarith
    have hp0 : 0 < 1 - tailF μ x / (1 + ε) := by linarith
    have hp1 : 1 - tailF μ x / (1 + ε) < 1 := by
      have : 0 < tailF μ x / (1 + ε) := by positivity
      linarith
    by_contra hc
    push Not at hc
    have := (quantile_le_iff μ hp0 hp1 x).mp hc
    linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    (∀ s : ℝ, 0 < s → 0 < tailF μ (xs - s)) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun s : ℝ => tailF μ (xs - c * s) / tailF μ (xs - s))
        (nhdsWithin 0 (Ioi 0)) (nhds (c ^ (-1 / γ))) := by
  obtain ⟨hapos, hrv⟩ := weibull_endpoint_regVar μ hμ γ hγ hD xs hxs
  have hpos : ∀ s : ℝ, 0 < s → 0 < tailF μ (xs - s) := by
    intro s hs; have := hxs.2 (xs - s) (by linarith); unfold tailF; linarith
  refine ⟨hpos, fun c hc => ?_⟩
  -- the tail tends to zero at the end-point
  have htail0 : Tendsto (fun s : ℝ => tailF μ (xs - s)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set t : ℝ := max 2 (2 / δ) with ht
    have ht1 : 1 < t := by linarith [le_max_left 2 (2 / δ)]
    have ht0 : 0 < t := by linarith
    have hUt := hapos t ht1
    have hcdf : 1 - 1 / t ≤ cdf μ (U μ t) := by
      have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht1
      have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                     linarith
      exact (quantile_le_iff μ hp0 hp1 (U μ t)).mp le_rfl
    have h1t : 1 / t < δ := by
      rw [div_lt_iff₀ ht0]
      have : 2 / δ ≤ t := le_max_right _ _
      rw [div_le_iff₀ hδ] at this; linarith
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < xs - U μ t by linarith)] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos s hs0)]
    have := (cdf μ).mono (show U μ t ≤ xs - s by linarith)
    unfold tailF; linarith
  have htx : Tendsto (fun s : ℝ => 1 / tailF μ (xs - s)) (nhdsWithin 0 (Ioi 0)) atTop := by
    have : Tendsto (fun s : ℝ => tailF μ (xs - s)) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htail0, eventually_nhdsWithin_of_forall fun s hs => hpos s hs⟩
    have h := this.inv_tendsto_nhdsGT_zero
    refine h.congr (fun x => ?_)
    simp [one_div]
  have hcs : Tendsto (fun s : ℝ => c * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
    · have : Tendsto (fun s : ℝ => c * s) (nhds 0) (nhds (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · exact mul_pos hc hs
  have htx' : Tendsto (fun s : ℝ => 1 / tailF μ (xs - c * s)) (nhdsWithin 0 (Ioi 0)) atTop :=
    htx.comp hcs
  have hF0 : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), 0 < cdf μ (xs - s) := by
    filter_upwards [htail0.eventually (gt_mem_nhds one_pos)] with s hs
    unfold tailF at hs; linarith
  have hF0c : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), 0 < cdf μ (xs - c * s) := hcs.eventually hF0
  have hF1 : ∀ s, 0 < s → cdf μ (xs - s) < 1 := fun s hs => by
    have := hpos s hs; unfold tailF at this; linarith
  have hspos : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), 0 < s := self_mem_nhdsWithin
  set L := c ^ (-1 / γ) with hL
  have hLpos : 0 < L := by positivity
  have hc1 : c ^ (1 / γ) * L = 1 := by
    rw [hL, ← Real.rpow_add hc, show 1 / γ + -1 / γ = 0 by ring, Real.rpow_zero]
  have hcore : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0),
      L / (1 + ε) ^ 2 < tailF μ (xs - c * s) / tailF μ (xs - s) ∧
        tailF μ (xs - c * s) / tailF μ (xs - s) < L * (1 + ε) ^ 2 := by
    intro ε hε
    have h1ε : (0 : ℝ) < 1 + ε := by linarith
    set lam := c ^ (1 / γ) / (1 + ε) with hlam
    set mu := c ^ (1 / γ) * (1 + ε) with hmu
    have hlam0 : 0 < lam := by positivity
    have hmu0 : 0 < mu := by positivity
    have hcγ : (c ^ (1 / γ)) ^ γ = c := by
      rw [← Real.rpow_mul hc.le, one_div_mul_cancel hγ.ne, Real.rpow_one]
    have hlamγ : c < lam ^ γ := by
      rw [hlam, Real.div_rpow (by positivity) h1ε.le, hcγ]
      exact lt_div_iff₀ (by positivity) |>.mpr (by
        have : (1 + ε) ^ γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hγ
        nlinarith)
    have hmuγ : mu ^ γ < c := by
      rw [hmu, Real.mul_rpow (by positivity) h1ε.le, hcγ]
      have : (1 + ε) ^ γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hγ
      nlinarith
    have hA := (hrv lam hlam0).comp htx
    have hB := (hrv mu hmu0).comp (htx.const_mul_atTop h1ε)
    filter_upwards [hA.eventually (lt_mem_nhds hlamγ), hB.eventually (gt_mem_nhds hmuγ),
      hF0, hF0c, hspos, htx.eventually (eventually_gt_atTop (2 / lam)),
      htx.eventually (eventually_gt_atTop 1), htx'.eventually (eventually_gt_atTop 1),
      htx.eventually (eventually_gt_atTop (2 / mu))]
      with s hAs hBs hFs hFcs hs0 hbig ht1 ht1' hbig2
    simp only [Function.comp] at hAs hBs
    have hcs0 : 0 < c * s := mul_pos hc hs0
    obtain ⟨hsx1, hsx2⟩ := U_sandwich μ hε hFs (hF1 s hs0)
    obtain ⟨hsc1, hsc2⟩ := U_sandwich μ hε hFcs (hF1 (c * s) hcs0)
    set t := 1 / tailF μ (xs - s) with ht
    set t' := 1 / tailF μ (xs - c * s) with ht'
    have htpos : 0 < t := by linarith
    have ht'pos : 0 < t' := by linarith
    have hratio : tailF μ (xs - c * s) / tailF μ (xs - s) = t / t' := by
      rw [ht, ht']; field_simp
    rw [hratio]
    have hat := hapos t ht1
    have ha1 := hapos ((1 + ε) * t) (by nlinarith)
    have hlt1 : 1 < lam * t := by
      rw [div_lt_iff₀ hlam0] at hbig; linarith
    constructor
    · -- t' < mu (1+ε) t
      have hlt : t' < mu * ((1 + ε) * t) := by
        by_contra hge
        push Not at hge
        have hm := U_mono μ (show 1 < mu * ((1 + ε) * t) by
          rw [div_lt_iff₀ hmu0] at hbig2
          nlinarith) hge
        rw [div_lt_iff₀ ha1] at hBs
        nlinarith
      rw [div_lt_div_iff₀ (by positivity) ht'pos]
      calc L * t' < L * (mu * ((1 + ε) * t)) := by gcongr
        _ = (c ^ (1 / γ) * L) * (1 + ε) ^ 2 * t := by rw [hmu]; ring
        _ = t * (1 + ε) ^ 2 := by rw [hc1]; ring
    · -- lam t < (1+ε) t'
      have hlt : lam * t < (1 + ε) * t' := by
        by_contra hge
        push Not at hge
        have hm := U_mono μ (show 1 < (1 + ε) * t' by nlinarith) hge
        rw [lt_div_iff₀ hat] at hAs
        have := mul_le_mul_of_nonneg_left (show s ≤ xs - U μ t by linarith) hc.le
        linarith
      rw [div_lt_iff₀ ht'pos]
      have : t = (lam * t) * (1 + ε) * L := by
        have : (lam * t) * (1 + ε) * L = (c ^ (1 / γ) * L) * t := by
          rw [hlam]; field_simp
        rw [this, hc1, one_mul]
      rw [this]
      calc lam * t * (1 + ε) * L < (1 + ε) * t' * (1 + ε) * L := by gcongr
        _ = L * (1 + ε) ^ 2 * t' := by ring
  rw [tendsto_order]
  constructor
  · intro l hl
    rcases le_or_gt l 0 with hl0 | hl0
    · filter_upwards [hspos] with s hs
      have : 0 < c * s := mul_pos hc hs
      exact lt_of_le_of_lt hl0 (div_pos (hpos _ this) (hpos _ hs))
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 ((L / l - 1) / 4) := ⟨_, rfl⟩
    have hLl : 1 < L / l := by rw [lt_div_iff₀ hl0]; linarith
    have hεpos : 0 < ε := hε ▸ lt_min one_pos (by linarith)
    have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
    have hε2 : ε ≤ (L / l - 1) / 4 := hε ▸ min_le_right _ _
    filter_upwards [hcore ε hεpos] with x hx
    refine lt_trans ?_ hx.1
    rw [lt_div_iff₀ (by positivity)]
    have : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have : l * (1 + 3 * ε) < L := by
      have := (lt_div_iff₀ hl0).mp (show 1 + 3 * ε < L / l by linarith)
      linarith
    nlinarith
  · intro u hu
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 ((u / L - 1) / 4) := ⟨_, rfl⟩
    have huL : 1 < u / L := by rw [lt_div_iff₀ hLpos]; linarith
    have hεpos : 0 < ε := hε ▸ lt_min one_pos (by linarith)
    have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
    have hε2 : ε ≤ (u / L - 1) / 4 := hε ▸ min_le_right _ _
    filter_upwards [hcore ε hεpos] with x hx
    refine lt_trans hx.2 ?_
    have h1 : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have h2 : L * (1 + 3 * ε) < u := by
      have := (lt_div_iff₀ hLpos).mp (show 1 + 3 * ε < u / L by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hLpos.le
    exact lt_of_le_of_lt h3 h2
