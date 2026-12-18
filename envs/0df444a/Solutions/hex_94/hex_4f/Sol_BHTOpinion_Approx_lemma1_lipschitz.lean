-- Prove2me | solution 1 for BHTOpinion.Approx.lemma1_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:22:28.097487+00:00
-- url     : https://prove2.me/submissions/560a2e2c-6d69-4a27-8659-ce0971d6a487

import Mathlib
import Definitions.hex_95.hex_e9.Def_BHTOpinion_Approx_Continuum

open MeasureTheory BHTOpinion.Continuum

namespace A_BHT

noncomputable def F (c t : ℝ) : ℝ := if |c - t| < 1 then t - c else 0

lemma F_meas (c : ℝ) : Measurable (F c) := by
  unfold F
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

lemma F_bound (c t : ℝ) : |F c t| ≤ 1 := by
  unfold F; split_ifs with h
  · rw [abs_sub_comm]; exact h.le
  · simp

lemma pw (a b s t δ : ℝ) (h1 : |s - t| ≤ δ) (h2 : |a - b| ≤ δ) :
    |F a s - F b t| ≤ 2 * δ +
      (if (1 - 2 * δ ≤ s - a ∧ s - a < 1 + 2 * δ) ∨ (1 - 2 * δ ≤ a - s ∧ a - s < 1 + 2 * δ)
        then 1 else 0) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h1
  rw [abs_le] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  unfold F
  by_cases ha : |a - s| < 1 <;> by_cases hb : |b - t| < 1 <;> simp only [ha, hb, if_true, if_false]
  · split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  · rw [abs_lt] at ha; rw [abs_lt, not_and_or, not_lt, not_lt] at hb
    obtain ⟨ha1, ha2⟩ := ha
    rw [if_pos]
    · rw [sub_zero, abs_le]; constructor <;> linarith
    · rcases hb with hb | hb
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · rw [abs_lt] at hb; rw [abs_lt, not_and_or, not_lt, not_lt] at ha
    obtain ⟨hb1, hb2⟩ := hb
    rw [if_pos]
    · rw [zero_sub, abs_neg, abs_le]; constructor <;> linarith
    · rcases ha with ha | ha
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · split_ifs <;> simp <;> linarith

lemma interval_cover (S : Set ℝ) (L : ℝ) (hL : 0 ≤ L) (hS : S ⊆ I)
    (hdiam : ∀ g1 ∈ S, ∀ g2 ∈ S, g1 < g2 → g2 - g1 ≤ L) :
    S ⊆ Set.Icc (sInf S) (sInf S + L) := by
  intro g hg
  have hbdd : BddBelow S := ⟨0, fun z hz => (hS hz).1⟩
  refine ⟨csInf_le hbdd hg, ?_⟩
  have : g - L ≤ sInf S := by
    apply le_csInf ⟨g, hg⟩
    intro g' hg'
    rcases lt_or_ge g' g with h | h
    · have := hdiam g' hg' g hg h; linarith
    · linarith
  linarith

end A_BHT

theorem solution (m : ℝ) (hm : 0 < m) (x y : ℝ → ℝ)
    (hx : BHTOpinion.Continuum.InXm m x) (hy : BHTOpinion.Continuum.InY y) (δ : ℝ)
    (hδ : ∀ γ ∈ BHTOpinion.Continuum.I, |x γ - y γ| ≤ δ) :
    ∀ α ∈ BHTOpinion.Continuum.I, |BHTOpinion.Continuum.opL x α - BHTOpinion.Continuum.opL y α|
      ≤ (2 + 8 / m) * δ := by
  intro α hα
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ α hα)
  have hI : MeasurableSet I := measurableSet_Icc
  set a := x α
  set b := y α
  -- measurability
  have hxm : AEMeasurable x (volume.restrict I) :=
    aemeasurable_restrict_of_monotoneOn hI hx.1.1
  have hym : AEMeasurable y (volume.restrict I) := by
    rw [aemeasurable_restrict_iff_comap_subtype hI]
    exact hy.1.aemeasurable
  have fxm : AEStronglyMeasurable (fun γ => A_BHT.F a (x γ)) (volume.restrict I) :=
    ((A_BHT.F_meas a).comp_aemeasurable hxm).aestronglyMeasurable
  have fym : AEStronglyMeasurable (fun γ => A_BHT.F b (y γ)) (volume.restrict I) :=
    ((A_BHT.F_meas b).comp_aemeasurable hym).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict I) := by
    rw [isFiniteMeasure_restrict]; exact measure_Icc_lt_top.ne
  have fxi : Integrable (fun γ => A_BHT.F a (x γ)) (volume.restrict I) :=
    Integrable.of_bound fxm 1 (Filter.Eventually.of_forall (fun γ => A_BHT.F_bound _ _))
  have fyi : Integrable (fun γ => A_BHT.F b (y γ)) (volume.restrict I) :=
    Integrable.of_bound fym 1 (Filter.Eventually.of_forall (fun γ => A_BHT.F_bound _ _))
  have eL : ∀ z : ℝ → ℝ, opL z α = ∫ γ in I, A_BHT.F (z α) (z γ) := by
    intro z; rfl
  rw [eL x, eL y, ← integral_sub fxi fyi]
  -- the exceptional sets
  set L := 4 * δ / m with hLdef
  have hL : 0 ≤ L := by positivity
  set S1 := {γ | γ ∈ I ∧ 1 - 2 * δ ≤ x γ - a ∧ x γ - a < 1 + 2 * δ}
  set S2 := {γ | γ ∈ I ∧ 1 - 2 * δ ≤ a - x γ ∧ a - x γ < 1 + 2 * δ}
  have slope : ∀ g1 ∈ I, ∀ g2 ∈ I, g1 < g2 → x g2 - x g1 < 4 * δ → g2 - g1 ≤ L := by
    intro g1 h1 g2 h2 h12 hlt
    have := hx.2 g1 h1 g2 h2 h12
    rw [hLdef, le_div_iff₀ hm]
    linarith
  have c1 := A_BHT.interval_cover S1 L hL (fun g hg => hg.1) (by
    intro g1 h1 g2 h2 h12
    exact slope g1 h1.1 g2 h2.1 h12 (by linarith [h1.2.1, h2.2.2]))
  have c2 := A_BHT.interval_cover S2 L hL (fun g hg => hg.1) (by
    intro g1 h1 g2 h2 h12
    exact slope g1 h1.1 g2 h2.1 h12 (by linarith [h1.2.2, h2.2.1]))
  set J := Set.Icc (sInf S1) (sInf S1 + L) ∪ Set.Icc (sInf S2) (sInf S2 + L)
  have hJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  set g : ℝ → ℝ := fun γ => 2 * δ + J.indicator 1 γ
  have gi : Integrable g (volume.restrict I) :=
    (integrable_const _).add ((integrable_indicator_iff hJ).2 (integrable_const _).integrableOn)
  have hpt : ∀ᵐ γ ∂(volume.restrict I), |A_BHT.F a (x γ) - A_BHT.F b (y γ)| ≤ g γ := by
    refine ae_restrict_of_forall_mem hI (fun γ hγ => ?_)
    have h1 := hδ γ hγ
    have := A_BHT.pw a b (x γ) (y γ) δ h1 (hδ α hα)
    refine this.trans ?_
    simp only [g]
    split_ifs with hc
    · have hJm : γ ∈ J := by
        rcases hc with hc | hc
        · exact Or.inl (c1 ⟨hγ, hc⟩)
        · exact Or.inr (c2 ⟨hγ, hc⟩)
      simp [Set.indicator_of_mem hJm]
    · have : 0 ≤ J.indicator (1 : ℝ → ℝ) γ := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
  calc |∫ γ in I, (A_BHT.F a (x γ) - A_BHT.F b (y γ))|
      ≤ ∫ γ in I, |A_BHT.F a (x γ) - A_BHT.F b (y γ)| := abs_integral_le_integral_abs
    _ ≤ ∫ γ in I, g γ := integral_mono_ae (fxi.sub fyi).abs gi hpt
    _ = 2 * δ * volume.real I + (volume.restrict I).real J := by
        simp only [g]
        rw [integral_add (integrable_const _) ((integrable_indicator_iff hJ).2
          (integrable_const _).integrableOn), integral_const, integral_indicator_one hJ]
        simp [measureReal_restrict_apply_univ, mul_comm]
    _ ≤ (2 + 8 / m) * δ := by
        have hIv : volume.real I = 1 := by simp [I, Real.volume_real_Icc]
        have hJv : (volume.restrict I).real J ≤ L + L := by
          calc (volume.restrict I).real J ≤ volume.real J := by
                rw [measureReal_restrict_apply hJ]
                exact measureReal_mono Set.inter_subset_left
                  (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
              _ ≤ volume.real (Set.Icc (sInf S1) (sInf S1 + L)) +
                  volume.real (Set.Icc (sInf S2) (sInf S2 + L)) := measureReal_union_le _ _
              _ = L + L := by simp [Real.volume_real_Icc, hL]
        rw [hIv]
        have : L + L = 8 / m * δ := by rw [hLdef]; ring
        nlinarith
