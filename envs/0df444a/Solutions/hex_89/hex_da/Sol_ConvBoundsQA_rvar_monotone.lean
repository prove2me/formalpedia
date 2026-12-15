-- Prove2me | solution 1 for ConvBoundsQA.rvar_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:51:32.756337+00:00
-- url     : https://prove2.me/submissions/bab1de0a-1084-4581-bd41-65a09933cba6

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_a1.hex_55.Def_ConvBoundsQA_R

open MeasureTheory Filter Topology

open ConvBoundsQA

lemma cb_qPlus_mono (μ : Measure ℝ) {t t' : ℝ} (h : t ≤ t') : qPlus t μ ≤ qPlus t' μ := by
  unfold qPlus
  apply sInf_le_sInf
  apply Set.image_mono
  intro x hx
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx

lemma cb_g_meas (μ : Measure ℝ) : Measurable (fun u : ℝ => qPlus (1 - u) μ) := by
  have : Antitone (fun u : ℝ => qPlus (1 - u) μ) := fun a b hab => cb_qPlus_mono μ (by linarith)
  exact this.measurable


lemma cb_exists_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    ∃ a : ℝ, μ (Set.Iic a) < ENNReal.ofReal v := by
  have h := ProbabilityTheory.tendsto_cdf_atBot μ
  have : ∀ᶠ x in atBot, ProbabilityTheory.cdf μ x < v := h.eventually (gt_mem_nhds hv)
  obtain ⟨x, hx⟩ := this.exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hv).mpr hx

lemma cb_exists_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : v < 1) :
    ∃ b : ℝ, ENNReal.ofReal v < μ (Set.Iic b) := by
  have h := ProbabilityTheory.tendsto_cdf_atTop μ
  have h1 : ∀ᶠ x in atTop, v < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds hv)
  have h2 : ∀ᶠ x in atTop, 0 < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds one_pos)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hx2).mpr hx1

/-- lower bound for qPlus from a point with small cdf -/
lemma cb_le_qPlus (μ : Measure ℝ) {v : ℝ} {a : ℝ} (ha : μ (Set.Iic a) ≤ ENNReal.ofReal v) :
    (a : EReal) ≤ qPlus v μ := by
  unfold qPlus
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le hx ((measure_mono (Set.Iic_subset_Iic.mpr hc.le)).trans ha)) (lt_irrefl _)

lemma cb_qPlus_le (μ : Measure ℝ) {v : ℝ} {b : ℝ} (hb : ENNReal.ofReal v < μ (Set.Iic b)) :
    qPlus v μ ≤ (b : EReal) := by
  unfold qPlus
  exact sInf_le ⟨b, hb, rfl⟩


lemma rm_pt (x : EReal) (m : ℝ) (h : x ≤ (m : EReal)) :
    x.toENNReal + ENNReal.ofReal (-m) ≤ (-x).toENNReal + ENNReal.ofReal m := by
  have hmax : ∀ a : ℝ, ENNReal.ofReal a = ENNReal.ofReal (max a 0) := by
    intro a
    rcases le_total a 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos h]
    · simp [h]
  induction x with
  | bot => simp
  | top => exact absurd h (not_le.mpr (EReal.coe_lt_top m))
  | coe r =>
    have hrm : r ≤ m := EReal.coe_le_coe_iff.mp h
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      hmax r, hmax (-m), hmax (-r), hmax m,
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total r 0 with h1 | h1 <;> rcases le_total m 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right h2]
      linarith
    · rw [max_eq_right h1, max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left h2]
      linarith
    · rw [max_eq_left h1, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right h2]
      linarith
    · rw [max_eq_left h1, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left h2]
      linarith

lemma rm_gneg_meas (μ : Measure ℝ) : Measurable (fun u : ℝ => (-qPlus (1 - u) μ).toENNReal) :=
  measurable_ereal_toENNReal.comp (continuous_neg.measurable.comp (cb_g_meas μ))

lemma rm_L1 (μ : Measure ℝ) (S : Set ℝ) (hS : MeasurableSet S) (m : ℝ)
    (h : ∀ u ∈ S, qPlus (1 - u) μ ≤ (m : EReal)) :
    (∫⁻ u in S, (qPlus (1 - u) μ).toENNReal) + ENNReal.ofReal (-m) * volume S ≤
      (∫⁻ u in S, (-qPlus (1 - u) μ).toENNReal) + ENNReal.ofReal m * volume S := by
  have key : ∫⁻ u in S, ((qPlus (1 - u) μ).toENNReal + ENNReal.ofReal (-m)) ≤
      ∫⁻ u in S, ((-qPlus (1 - u) μ).toENNReal + ENNReal.ofReal m) :=
    setLIntegral_mono' hS (fun u hu => rm_pt _ m (h u hu))
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    setLIntegral_const, setLIntegral_const] at key
  exact key

lemma rm_L2 (μ : Measure ℝ) (S : Set ℝ) (hS : MeasurableSet S) (m : ℝ)
    (h : ∀ u ∈ S, (m : EReal) ≤ qPlus (1 - u) μ) :
    (∫⁻ u in S, (-qPlus (1 - u) μ).toENNReal) + ENNReal.ofReal m * volume S ≤
      (∫⁻ u in S, (qPlus (1 - u) μ).toENNReal) + ENNReal.ofReal (-m) * volume S := by
  have key : ∫⁻ u in S, ((-qPlus (1 - u) μ).toENNReal + ENNReal.ofReal m) ≤
      ∫⁻ u in S, ((qPlus (1 - u) μ).toENNReal + ENNReal.ofReal (-m)) := by
    apply setLIntegral_mono' hS
    intro u hu
    have := rm_pt (-qPlus (1 - u) μ) (-m) (by
      rw [EReal.coe_neg, EReal.neg_le_neg_iff]; exact h u hu)
    rw [neg_neg, neg_neg] at this
    exact this
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    setLIntegral_const, setLIntegral_const] at key
  exact key

lemma rm_toReal {p n : NNReal} {m s : ℝ} (hs : 0 ≤ s)
    (h : (p : ENNReal) + ENNReal.ofReal (-m) * ENNReal.ofReal s ≤
      (n : ENNReal) + ENNReal.ofReal m * ENNReal.ofReal s) :
    (p : ℝ) - n ≤ m * s := by
  have h' : ((p + Real.toNNReal (-m) * Real.toNNReal s : NNReal) : ENNReal) ≤
      ((n + Real.toNNReal m * Real.toNNReal s : NNReal) : ENNReal) := by
    push_cast
    exact h
  have h2 := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp h')
  push_cast at h2
  rw [Real.coe_toNNReal', Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left hs] at h2
  have hm : max m 0 - max (-m) 0 = m := by
    rcases le_total m 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
  have : m * s = max m 0 * s - max (-m) 0 * s := by rw [← sub_mul, hm]
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (t s β₀ : ℝ) (ht : 0 ≤ t)
    (hts : t < t + s) (hts1 : t + s ≤ 1) (hβ₀ : β₀ ∈ Set.Icc s (t + s)) :
    R t s μ ≤ R (t + s - β₀) β₀ μ := by
  obtain ⟨hβs, hβts⟩ := hβ₀
  have hs : 0 < s := by linarith
  have hβ0 : 0 < β₀ := by linarith
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · have : β₀ = s := by linarith
    subst this
    rw [show t + β₀ - β₀ = t by ring]
  -- now 0 < t
  obtain ⟨a₀, ha₀⟩ := cb_exists_lt μ (show 0 < 1 - t by linarith)
  obtain ⟨b₀, hb₀⟩ := cb_exists_gt μ (show 1 - t < 1 by linarith)
  have hlow : (a₀ : EReal) ≤ qPlus (1 - t) μ := cb_le_qPlus μ ha₀.le
  have hup : qPlus (1 - t) μ ≤ (b₀ : EReal) := cb_qPlus_le μ hb₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, qPlus (1 - t) μ = (m : EReal) := by
    refine ⟨(qPlus (1 - t) μ).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
    · intro htop; rw [htop] at hup; exact absurd hup (not_le.mpr (EReal.coe_lt_top b₀))
    · intro hbot; rw [hbot] at hlow; exact absurd hlow (not_le.mpr (EReal.bot_lt_coe a₀))
  set a := t + s - β₀ with ha
  have hat : a ≤ t := by rw [ha]; linarith
  have hℓ : 0 ≤ t - a := by linarith
  -- pieces
  set P₁ := ∫⁻ u in Set.Ioc t (t + s), (qPlus (1 - u) μ).toENNReal with hP₁
  set N₁ := ∫⁻ u in Set.Ioc t (t + s), (-qPlus (1 - u) μ).toENNReal with hN₁
  set Pl := ∫⁻ u in Set.Ioc a t, (qPlus (1 - u) μ).toENNReal with hPl
  set Nl := ∫⁻ u in Set.Ioc a t, (-qPlus (1 - u) μ).toENNReal with hNl
  have hRP1 : RPos t s μ = P₁ := by
    unfold RPos; rw [hP₁]; exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  have hRN1 : RNeg t s μ = N₁ := by
    unfold RNeg; rw [hN₁]; exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  have hab : a + β₀ = t + s := by rw [ha]; ring
  have hunion : Set.Ioc a t ∪ Set.Ioc t (t + s) = Set.Ioc a (t + s) :=
    Set.Ioc_union_Ioc_eq_Ioc hat (by linarith)
  have hdisj : Disjoint (Set.Ioc a t) (Set.Ioc t (t + s)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx'.1)
  have hRP2 : RPos a β₀ μ = Pl + P₁ := by
    unfold RPos
    rw [hab, setLIntegral_congr Ioc_ae_eq_Icc.symm, ← hunion,
      lintegral_union measurableSet_Ioc hdisj]
  have hRN2 : RNeg a β₀ μ = Nl + N₁ := by
    unfold RNeg
    rw [hab, setLIntegral_congr Ioc_ae_eq_Icc.symm, ← hunion,
      lintegral_union measurableSet_Ioc hdisj]
  have hg1 : ∀ u ∈ Set.Ioc t (t + s), qPlus (1 - u) μ ≤ (m : EReal) := by
    intro u hu; rw [← hm]; exact cb_qPlus_mono μ (by linarith [hu.1])
  have hgl : ∀ u ∈ Set.Ioc a t, (m : EReal) ≤ qPlus (1 - u) μ := by
    intro u hu; rw [← hm]; exact cb_qPlus_mono μ (by linarith [hu.2])
  have E1 := rm_L1 μ _ measurableSet_Ioc m hg1
  have E2 := rm_L2 μ _ measurableSet_Ioc m hgl
  rw [Real.volume_Ioc, show t + s - t = s by ring, ← hP₁, ← hN₁] at E1
  rw [Real.volume_Ioc, ← hPl, ← hNl] at E2
  have hP1fin : P₁ ≠ ⊤ := by
    have : P₁ ≤ ∫⁻ u in Set.Ioc t (t + s), ENNReal.ofReal m := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      rw [← EReal.real_coe_toENNReal]
      exact EReal.toENNReal_le_toENNReal (hg1 u hu)
    rw [setLIntegral_const, Real.volume_Ioc] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  have hNlfin : Nl ≠ ⊤ := by
    have : Nl ≤ ∫⁻ u in Set.Ioc a t, ENNReal.ofReal (-m) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
      exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hgl u hu))
    rw [setLIntegral_const, Real.volume_Ioc] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  have hsinv : (0 : EReal) < ((s⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.mpr hs
  have hβinv : (0 : EReal) < ((β₀⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.mpr hβ0
  unfold R
  rw [hRP1, hRN1, hRP2, hRN2]
  by_cases hN1 : N₁ = ⊤
  · rw [hN1, EReal.coe_ennreal_top, EReal.sub_top, EReal.mul_bot_of_pos hsinv]
    exact bot_le
  by_cases hPl' : Pl = ⊤
  · have hNn : ((Nl + N₁ : ENNReal) : EReal) ≠ ⊤ := by
      rw [Ne, EReal.coe_ennreal_eq_top_iff]
      exact ENNReal.add_ne_top.mpr ⟨hNlfin, hN1⟩
    rw [hPl', top_add, EReal.coe_ennreal_top, EReal.top_sub hNn, EReal.mul_top_of_pos hβinv]
    exact le_top
  obtain ⟨p₁, hp₁⟩ : ∃ p : NNReal, P₁ = p := ⟨P₁.toNNReal, (ENNReal.coe_toNNReal hP1fin).symm⟩
  obtain ⟨n₁, hn₁⟩ : ∃ p : NNReal, N₁ = p := ⟨N₁.toNNReal, (ENNReal.coe_toNNReal hN1).symm⟩
  obtain ⟨pl, hpl⟩ : ∃ p : NNReal, Pl = p := ⟨Pl.toNNReal, (ENNReal.coe_toNNReal hPl').symm⟩
  obtain ⟨nl, hnl⟩ : ∃ p : NNReal, Nl = p := ⟨Nl.toNNReal, (ENNReal.coe_toNNReal hNlfin).symm⟩
  rw [hp₁, hn₁] at E1
  rw [hpl, hnl] at E2
  have hA : (p₁ : ℝ) - n₁ ≤ m * s := rm_toReal hs.le E1
  have hB : (nl : ℝ) - pl ≤ (-m) * (t - a) := by
    apply rm_toReal hℓ
    rw [neg_neg]
    exact E2
  rw [hp₁, hn₁, hpl, hnl, ← ENNReal.coe_add, ← ENNReal.coe_add]
  have c1 : ∀ x : NNReal, ((x : ENNReal) : EReal) = ((x : ℝ) : EReal) := fun x => rfl
  rw [c1, c1, c1, c1, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.coe_le_coe_iff]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hs hβ0]
  have hta : t - a = β₀ - s := by rw [ha]; ring
  rw [hta] at hB
  have hℓ' : 0 ≤ β₀ - s := by linarith
  have h1 := mul_le_mul_of_nonneg_right hA hℓ'
  have h2 := mul_le_mul_of_nonneg_left hB hs.le
  nlinarith [h1, h2]
