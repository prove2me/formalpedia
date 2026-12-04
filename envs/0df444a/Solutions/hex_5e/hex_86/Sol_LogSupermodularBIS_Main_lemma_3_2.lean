-- Prove2me | solution 1 for LogSupermodularBIS.Main.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:06:28.290491+00:00
-- url     : https://prove2.me/submissions/77201dbc-5ec1-47ff-89cc-e30096f11496

import Definitions.hex_5b.hex_a6.Def_LogSupermodularBIS_Main_Interaction

open MeasureTheory Set


namespace LSB32

open LogSupermodularBIS.Main

noncomputable def L (u : ℝ) : ℝ := Real.log u - Real.log (1 - u)

lemma L_intervalIntegrable (a b : ℝ) : IntervalIntegrable L volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) volume a b := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 1 - b) (b := 1 - a))
    simpa using (this.comp_sub_left 1).symm
  exact intervalIntegral.intervalIntegrable_log'.sub h1

lemma logit_eq_L {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : logit u = L u := by
  unfold logit L
  rw [Real.log_div hu.1.ne' (by linarith [hu.2])]

lemma integral_L (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u in (1 - p)..1, L u = H p := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => -Real.binEntropy u)
    (f' := L) (a := 1 - p) (b := 1) (by linarith)
    (Real.binEntropy_continuous.neg.continuousOn)
    (fun x hx => by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hx1 : x ≠ 1 := by linarith [hx.2]
      have := (Real.hasDerivAt_binEntropy hx0 hx1).neg
      exact this.congr_deriv (by unfold L; ring))
    (L_intervalIntegrable _ _)
  rw [key]; simp [H]

lemma integrableOn_L : IntegrableOn L (Ioo (0:ℝ) 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (L_intervalIntegrable 0 1)).mono_set
    Ioo_subset_Ioc_self

noncomputable def ψ (p u : ℝ) : ℝ := if 1 - p ≤ u then 1 else 0

lemma measurable_ψ (p : ℝ) : Measurable (ψ p) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

lemma integral_mul_ψ (f : ℝ → ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u in Ioo (0:ℝ) 1, f u * ψ p u = ∫ u in Ioo (1 - p) 1, f u := by
  have h1 : ∫ u in Ioo (0:ℝ) 1, f u * ψ p u = ∫ u in Ioo (0:ℝ) 1, (Ici (1 - p)).indicator f u := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
    simp only [ψ, indicator, mem_Ici]
    split_ifs <;> simp
  rw [h1, setIntegral_indicator measurableSet_Ici]
  rcases eq_or_lt_of_le hp1 with h | h
  · subst h
    have : Ioo (0:ℝ) 1 ∩ Ici (1 - 1) = Ioo (1 - 1) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ici]; constructor
      · rintro ⟨⟨a, b⟩, _⟩; exact ⟨by linarith, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨by linarith, b⟩, by linarith⟩
    rw [this]
  · have : Ioo (0:ℝ) 1 ∩ Ici (1 - p) = Ico (1 - p) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]; constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨by linarith, b⟩, a⟩
    rw [this, integral_Ico_eq_integral_Ioo]

lemma integral_logit_ψ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u in Ioo (0:ℝ) 1, logit u * ψ p u = H p := by
  have h1 : ∫ u in Ioo (0:ℝ) 1, logit u * ψ p u = ∫ u in Ioo (0:ℝ) 1, L u * ψ p u :=
    setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only [logit_eq_L hu])
  rw [h1, integral_mul_ψ L p hp0 hp1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), integral_L p hp0 hp1]

lemma integral_ψ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u in Ioo (0:ℝ) 1, ψ p u = p := by
  have := integral_mul_ψ (fun _ => (1:ℝ)) p hp0 hp1
  simp only [one_mul] at this
  rw [this]; simp [hp0]

lemma measurable_logit : Measurable logit := by
  unfold logit; fun_prop

end LSB32

open LSB32 in
theorem solution (ϕ : ℝ → ℝ) (hϕ : Measurable ϕ)
    (hrange : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ϕ u ∈ Set.Icc (0 : ℝ) 1) (p : ℝ)
    (hp : ∫ u in Set.Ioo (0 : ℝ) 1, ϕ u = p) :
    (∫ u in Set.Ioo (0 : ℝ) 1, LogSupermodularBIS.Main.logit u * ϕ u) ≤
      LogSupermodularBIS.Main.H p ∧
    ((∫ u in Set.Ioo (0 : ℝ) 1, LogSupermodularBIS.Main.logit u * ϕ u) =
        LogSupermodularBIS.Main.H p →
      ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)),
        ϕ u = if 1 - p ≤ u then 1 else 0) := by
  open LogSupermodularBIS.Main in
  set μ := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1) with hμ
  have hmem : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hϕi : Integrable ϕ μ := by
    refine (integrable_const (1:ℝ)).mono' hϕ.aestronglyMeasurable ?_
    filter_upwards [hmem] with u hu
    have := hrange u hu
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hLϕi : Integrable (fun u => L u * ϕ u) μ := by
    refine integrableOn_L.norm.mono' ?_ ?_
    · exact ((integrableOn_L).aestronglyMeasurable).mul hϕ.aestronglyMeasurable
    · filter_upwards [hmem] with u hu
      have := hrange u hu
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hψi : ∀ q, Integrable (ψ q) μ := fun q => by
    refine (integrable_const (1:ℝ)).mono' (measurable_ψ q).aestronglyMeasurable ?_
    refine ae_of_all _ (fun u => ?_)
    unfold ψ; split_ifs <;> simp
  have hLψi : ∀ q, Integrable (fun u => L u * ψ q u) μ := fun q => by
    refine integrableOn_L.norm.mono' ?_ ?_
    · exact ((integrableOn_L).aestronglyMeasurable).mul (measurable_ψ q).aestronglyMeasurable
    · refine ae_of_all _ (fun u => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by unfold ψ; split_ifs <;> simp)
  have hI : ∫ u in Ioo (0:ℝ) 1, logit u * ϕ u = ∫ u in Ioo (0:ℝ) 1, L u * ϕ u :=
    setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only [logit_eq_L hu])
  have hp0 : 0 ≤ p := hp ▸ setIntegral_nonneg measurableSet_Ioo (fun u hu => (hrange u hu).1)
  have hp1 : p ≤ 1 := by
    rw [← hp]
    have : ∫ u in Ioo (0:ℝ) 1, ϕ u ≤ ∫ u in Ioo (0:ℝ) 1, (1:ℝ) :=
      setIntegral_mono_on hϕi (integrable_const 1) measurableSet_Ioo
        (fun u hu => (hrange u hu).2)
    simpa [Real.volume_Ioo] using this
  -- if ϕ = ψ p a.e., both claims follow
  have hfin : (ϕ =ᵐ[μ] ψ p) → ((∫ u in Ioo (0:ℝ) 1, logit u * ϕ u) ≤ H p ∧
      ((∫ u in Ioo (0:ℝ) 1, logit u * ϕ u) = H p →
        ∀ᵐ u ∂μ, ϕ u = if 1 - p ≤ u then 1 else 0)) := fun hae => by
    have hval : ∫ u in Ioo (0:ℝ) 1, logit u * ϕ u = H p := by
      rw [← integral_logit_ψ p hp0 hp1]
      refine integral_congr_ae ?_
      filter_upwards [hae] with u hu; rw [hu]
    refine ⟨hval.le, fun _ => ?_⟩
    filter_upwards [hae] with u hu; rw [hu]; rfl
  rcases eq_or_lt_of_le hp0 with h0 | h0
  · -- p = 0
    subst h0
    apply hfin
    have hz : ϕ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hmem] with u hu; exact (hrange u hu).1) hϕi).1 hp
    filter_upwards [hz, hmem] with u hu hu'
    rw [hu]; simp only [ψ, sub_zero, Pi.zero_apply]
    rw [if_neg (by linarith [hu'.2])]
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · -- p = 1
    subst h1
    apply hfin
    have hnn : 0 ≤ᵐ[μ] (fun u => 1 - ϕ u) := by
      filter_upwards [hmem] with u hu; show (0:ℝ) ≤ 1 - ϕ u; linarith [(hrange u hu).2]
    have hint : ∫ u, (1 - ϕ u) ∂μ = 0 := by
      rw [integral_sub (integrable_const 1) hϕi, hμ, hp]; simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hϕi)).1 hint
    filter_upwards [hz, hmem] with u hu hu'
    simp only [Pi.zero_apply] at hu
    simp only [ψ, sub_self]
    rw [if_pos hu'.1.le]; linarith
  -- 0 < p < 1
  set c := L (1 - p) with hc
  have hc' : c = Real.log (1 - p) - Real.log p := by rw [hc, L]; ring_nf
  have hLc : ∀ u ∈ Ioo (0:ℝ) 1, (1 - p ≤ u → c ≤ L u) ∧ (u < 1 - p → L u < c) ∧
      (1 - p < u → c < L u) := by
    intro u hu
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := Real.log_le_log (by linarith) h
      have := Real.log_le_log (by linarith [hu.2]) (show 1 - u ≤ p by linarith)
      rw [hc', L]; linarith
    · have := Real.log_lt_log hu.1 h
      have := Real.log_lt_log (by linarith) (show p < 1 - u by linarith)
      rw [hc', L]; linarith
    · have := Real.log_lt_log (by linarith) h
      have := Real.log_lt_log (by linarith [hu.2]) (show 1 - u < p by linarith)
      rw [hc', L]; linarith
  set g : ℝ → ℝ := fun u => (L u - c) * (ψ p u - ϕ u) with hg
  have hgnn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hmem] with u hu
    obtain ⟨a, b, -⟩ := hLc u hu
    have hr := hrange u hu
    simp only [hg, ψ, Pi.zero_apply]
    split_ifs with h
    · exact mul_nonneg (by linarith [a h]) (by linarith [hr.2])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [b (not_le.1 h)]) (by linarith [hr.1])
  have hgi : Integrable g μ := by
    have : g = fun u => (L u * ψ p u - L u * ϕ u) - (c * ψ p u - c * ϕ u) := by
      funext u; simp only [hg]; ring
    rw [this]
    exact ((hLψi p).sub hLϕi).sub (((hψi p).const_mul c).sub (hϕi.const_mul c))
  have hgint : ∫ u, g u ∂μ = H p - ∫ u in Ioo (0:ℝ) 1, logit u * ϕ u := by
    have : g = fun u => (L u * ψ p u - L u * ϕ u) - (c * ψ p u - c * ϕ u) := by
      funext u; simp only [hg]; ring
    rw [this]
    simp only []
    have i1 : Integrable (fun u => L u * ψ p u - L u * ϕ u) μ := (hLψi p).sub hLϕi
    have i2 : Integrable (fun u => c * ψ p u - c * ϕ u) μ :=
      ((hψi p).const_mul c).sub (hϕi.const_mul c)
    have i3 : Integrable (fun u => c * ψ p u) μ := (hψi p).const_mul c
    have i4 : Integrable (fun u => c * ϕ u) μ := hϕi.const_mul c
    rw [integral_sub i1 i2, integral_sub (hLψi p) hLϕi, integral_sub i3 i4,
      integral_const_mul, integral_const_mul, hI]
    have e1 := integral_logit_ψ p hp0 hp1
    have e2 : ∫ u in Ioo (0:ℝ) 1, logit u * ψ p u = ∫ u in Ioo (0:ℝ) 1, L u * ψ p u :=
      setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only [logit_eq_L hu])
    have e3 := integral_ψ p hp0 hp1
    rw [hμ] at *
    rw [← e2, e1, e3, hp]; ring
  have hge : 0 ≤ ∫ u, g u ∂μ := integral_nonneg_of_ae hgnn
  refine ⟨by linarith, fun heq => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae hgnn hgi).1 (by rw [hgint, heq]; ring)
  have hne : ∀ᵐ u ∂μ, u ∉ ({1 - p} : Set ℝ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 - p)))
  filter_upwards [hz, hmem, hne] with u hu hu' hu''
  simp only [hg, Pi.zero_apply, mul_eq_zero] at hu
  rcases hu with h | h
  · exfalso
    obtain ⟨-, b, d⟩ := hLc u hu'
    rcases lt_trichotomy u (1 - p) with h' | h' | h'
    · linarith [b h']
    · exact hu'' h'
    · linarith [d h']
  · have : ϕ u = ψ p u := by linarith
    rw [this]; rfl
