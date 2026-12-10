-- Prove2me | solution 1 for OnlineWass.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:33:33.38835+00:00
-- url     : https://prove2.me/submissions/69eddb64-6ac8-46a3-8b92-ee76944f59fa

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan

open MeasureTheory

namespace OnlineWassPortLem5

open OnlineWass

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma continuous_f_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    Continuous (fun z : M.X × Θ => M.f z.1.1 z.2) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  have hcont_x := (Metric.continuousOn_iff.mp (hA.continuousOn_f θ) x hx (ε / 2) (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_x
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.f y θ - M.f x θ| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.f y θ' - M.f y θ| < ε / 2 :=
    lt_of_le_of_lt (dist_f_g_le M hA hρ hy θ' θ).1 (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.f y θ' - M.f x θ| = |(M.f y θ' - M.f y θ) + (M.f y θ - M.f x θ)| := by ring_nf
    _ ≤ |M.f y θ' - M.f y θ| + |M.f y θ - M.f x θ| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private lemma integrable_f_xhat {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {xhat : Θ → Fin k → ℝ} (hmeas : Measurable xhat) (hmem : ∀ θ, xhat θ ∈ M.X) :
    Integrable (fun θ => M.f (xhat θ) θ) Q := by
  have hpair : Measurable (fun θ : Θ => ((⟨xhat θ, hmem θ⟩ : M.X), θ)) :=
    (hmeas.subtype_mk).prodMk measurable_id
  refine Integrable.of_bound ((continuous_f_comp M hA hρ).measurable.comp hpair).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]; exact hA.abs_f_le (xhat θ) (hmem θ) θ)

private lemma integrable_g_xhat {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {xhat : Θ → Fin k → ℝ} (hmeas : Measurable xhat) (hmem : ∀ θ, xhat θ ∈ M.X) (i : Fin m) :
    Integrable (fun θ => M.g (xhat θ) θ i) Q := by
  have hpair : Measurable (fun θ : Θ => ((⟨xhat θ, hmem θ⟩ : M.X), θ)) :=
    (hmeas.subtype_mk).prodMk measurable_id
  refine Integrable.of_bound ((continuous_g_comp M hA hρ i).measurable.comp hpair).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hmem θ) θ i)]
      exact hA.g_le_one _ (hmem θ) θ i)

private lemma integrable_h {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q : Measure Θ) [IsProbabilityMeasure Q] (p : Fin m → ℝ) (hp : 0 ≤ p) :
    Integrable (fun θ => h M p θ) Q := by
  set L : ℝ := 1 + ∑ i, p i
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
    linarith
  have hbdd : ∀ θ, BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := fun θ => by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
    have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]
  have hlip : ∀ θ θ', |h M p θ - h M p θ'| ≤ L * dist θ θ' := fun θ θ' => by
    have hpt : ∀ x ∈ M.X, |M.lagrangian p x θ - M.lagrangian p x θ'| ≤ L * dist θ θ' := by
      intro x hx
      obtain ⟨hf, hg⟩ := dist_f_g_le M hA hρ hx θ θ'
      have hdiff : M.lagrangian p x θ - M.lagrangian p x θ' =
          (M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i) := by
        unfold Model.lagrangian
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdiff]
      calc |(M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i)|
          ≤ |M.f x θ - M.f x θ'| + |∑ i, p i * (M.g x θ i - M.g x θ' i)| := abs_sub _ _
        _ ≤ dist θ θ' + ∑ i, |p i * (M.g x θ i - M.g x θ' i)| :=
            add_le_add hf (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ dist θ θ' + ∑ i, p i * dist θ θ' :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_of_nonneg (hp i)]; exact mul_le_mul_of_nonneg_left (hg i) (hp i))
        _ = L * dist θ θ' := by rw [← Finset.sum_mul]; dsimp [L]; ring
    have h1 : h M p θ ≤ h M p θ' + L * dist θ θ' := by
      unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [le_csSup (hbdd θ') ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).2]
    have h2 : h M p θ' ≤ h M p θ + L * dist θ θ' := by
      unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [le_csSup (hbdd θ) ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).1]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hcont : Continuous (fun θ : Θ => h M p θ) := by
    rw [Metric.continuous_iff]; intro θ ε hε
    refine ⟨ε / (L + 1), by positivity, fun θ' hlt => ?_⟩
    rw [Real.dist_eq]
    calc |h M p θ' - h M p θ| ≤ L * dist θ' θ := hlip θ' θ
      _ ≤ (L + 1) * dist θ' θ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h0 : M.lagrangian p 0 θ ≤ h M p θ := le_csSup (hbdd θ) ⟨0, hA.zero_mem, rfl⟩
    have h0_eq : M.lagrangian p 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
    linarith [(abs_le.mp (hA.abs_f_le 0 hA.zero_mem θ)).1]
  · unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
    have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]

end OnlineWassPortLem5

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (_hT : 0 < T) (c : Fin m → ℝ)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (phat : Fin m → ℝ) (xhat : Θ → Fin k → ℝ) :
    (0 ≤ phat → Measurable xhat → (∀ θ, xhat θ ∈ M.X) →
      (∀ θ, IsMaxOn (fun x => M.lagrangian phat x θ) M.X (xhat θ)) →
      ∀ (t : Fin T) (p : Fin m → ℝ), 0 ≤ p →
        ∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat ≤
          ∑ i, gammaHat M Phat xhat t i * p i + LQ M (Phat t) p) ∧
    (IsFluidPlan M c Phat phat xhat →
      dual M c Phat phat = ∑ t, (∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat) ∧
      IsDualMinimizer M c Phat phat) := by
  have hpart1 :
      0 ≤ phat → Measurable xhat → (∀ θ, xhat θ ∈ M.X) →
      (∀ θ, IsMaxOn (fun x => M.lagrangian phat x θ) M.X (xhat θ)) →
      ∀ (t : Fin T) (p : Fin m → ℝ), 0 ≤ p →
        ∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat ≤
          ∑ i, gammaHat M Phat xhat t i * p i + LQ M (Phat t) p := by
    intro hphat hmeas hmem hmax t p hp
    have hint_f := OnlineWassPortLem5.integrable_f_xhat M hA hρ (Phat t) hmeas hmem
    have hint_g := fun i => OnlineWassPortLem5.integrable_g_xhat M hA hρ (Phat t) hmeas hmem i
    have hint_hp := OnlineWassPortLem5.integrable_h M hA hρ (Phat t) p hp
    have hbdd_p : ∀ θ, BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := fun θ => by
      refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
      have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
      linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]
    have hh_phat : ∀ θ, h M phat θ = M.lagrangian phat (xhat θ) θ := fun θ => by
      unfold h
      refine le_antisymm ?_ (le_csSup ?_ ⟨xhat θ, hmem θ, rfl⟩)
      · refine csSup_le ⟨_, ⟨xhat θ, hmem θ, rfl⟩⟩ ?_
        rintro _ ⟨x, hx, rfl⟩; exact hmax θ hx
      · refine ⟨M.lagrangian phat (xhat θ) θ, ?_⟩
        rintro _ ⟨x, hx, rfl⟩; exact hmax θ hx
    have hh_p_ge : ∀ θ, M.lagrangian p (xhat θ) θ ≤ h M p θ := fun θ =>
      le_csSup (hbdd_p θ) ⟨xhat θ, hmem θ, rfl⟩
    have hlhs : ∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat =
        ∫ θ, M.f (xhat θ) θ ∂Phat t := by
      unfold LQ gammaHat
      simp_rw [hh_phat, Model.lagrangian]
      rw [integral_sub hint_f (integrable_finsetSum _ fun i _ => (hint_g i).const_mul (phat i)),
          integral_finsetSum _ fun i _ => (hint_g i).const_mul (phat i)]
      simp_rw [integral_const_mul, mul_comm (phat _)]
      ring
    have hrhs : ∫ θ, M.f (xhat θ) θ ∂Phat t ≤ ∑ i, gammaHat M Phat xhat t i * p i + LQ M (Phat t) p := by
      have hint_lag : Integrable (fun θ => M.lagrangian p (xhat θ) θ) (Phat t) :=
        hint_f.sub (integrable_finsetSum _ fun i _ => (hint_g i).const_mul (p i))
      have hle := integral_mono hint_lag hint_hp hh_p_ge
      unfold LQ gammaHat
      unfold Model.lagrangian at hle
      rw [integral_sub hint_f (integrable_finsetSum _ fun i _ => (hint_g i).const_mul (p i)),
          integral_finsetSum _ fun i _ => (hint_g i).const_mul (p i)] at hle
      simp_rw [integral_const_mul] at hle
      have hcomm : ∑ i, p i * ∫ θ, M.g (xhat θ) θ i ∂Phat t =
          ∑ i, (∫ θ, M.g (xhat θ) θ i ∂Phat t) * p i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    linarith
  refine ⟨hpart1, fun hplan => ?_⟩
  have hsum_eq : ∑ i, phat i * c i = ∑ t, ∑ i, gammaHat M Phat xhat t i * phat i := by
    have hslack := hplan.slackness
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hslack
    have heq : ∑ i, phat i * c i = ∑ i, phat i * ∑ t, gammaHat M Phat xhat t i := sub_eq_zero.mp hslack
    rw [heq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdual_eq : dual M c Phat phat = ∑ t, (∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat) := by
    unfold dual
    rw [Finset.sum_add_distrib, hsum_eq]
  refine ⟨hdual_eq, hplan.phat_nonneg, fun p hp => ?_⟩
  rw [hdual_eq]
  have hbud : ∑ t, ∑ i, gammaHat M Phat xhat t i * p i ≤ ∑ i, p i * c i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hplan.budget_le i) (hp i)
  have hstep : ∑ t, (∑ i, gammaHat M Phat xhat t i * phat i + LQ M (Phat t) phat) ≤
      ∑ t, (∑ i, gammaHat M Phat xhat t i * p i + LQ M (Phat t) p) :=
    Finset.sum_le_sum fun t _ =>
      hpart1 hplan.phat_nonneg hplan.measurable_xhat hplan.xhat_mem hplan.isMaxOn t p hp
  unfold dual
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep
  rw [Finset.sum_add_distrib]
  linarith
