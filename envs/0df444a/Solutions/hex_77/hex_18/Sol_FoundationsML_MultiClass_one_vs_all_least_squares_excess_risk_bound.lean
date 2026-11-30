-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_least_squares_excess_risk_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:44.974232+00:00
-- url     : https://prove2.me/submissions/c0d7e922-dcbb-467d-8590-fcf7426e8bb2

import Mathlib

open MeasureTheory Finset

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let W : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun q g =>
      ∑ c, (q c * (1 - g c) ^ 2 + (1 - q c) * (1 + g c) ^ 2)
    let ΔW : X → ℝ := fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    (∀ q g, W q g = ∑ c, (g c - (2 * q c - 1)) ^ 2 + ∑ c, 4 * q c * (1 - q c)) ∧
    (∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ Real.sqrt ((∫ x, ΔW x ∂μ) / 2)) := by
  intro W ΔW e
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hW : ∀ q g, W q g = ∑ c, (g c - (2 * q c - 1)) ^ 2 + ∑ c, 4 * q c * (1 - q c) := by
    intro q g; simp only [W, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hpt : ∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x := by
    intro x
    obtain ⟨m, -, hm⟩ := exists_max_image univ (η x) univ_nonempty
    have hsup : univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) = η x m :=
      le_antisymm (sup'_le _ _ fun c _ => hm c (mem_univ c)) (le_sup' _ (mem_univ m))
    have he : e x = η x m - η x (T x) := by simp only [e, hsup]
    have he0 : 0 ≤ e x := by rw [he]; linarith [hm (T x) (mem_univ _)]
    refine ⟨he0, ?_⟩
    have hΔ0 : ∀ c, 0 ≤ (f x c - (2 * η x c - 1)) ^ 2 := fun c => sq_nonneg _
    by_cases htm : T x = m
    · have : e x = 0 := by rw [he, htm]; ring
      rw [this]; simp only [ΔW]; nlinarith [sum_nonneg fun c (_ : c ∈ univ) => hΔ0 c]
    · have hpair := sum_le_sum_of_subset_of_nonneg
        (f := fun c => (f x c - (2 * η x c - 1)) ^ 2) (subset_univ {T x, m})
        (fun c _ _ => hΔ0 c)
      rw [sum_pair htm] at hpair
      have hft := hT x m
      simp only [ΔW]
      set u := f x (T x) - (2 * η x (T x) - 1)
      set v := f x m - (2 * η x m - 1)
      have huv : 2 * e x ≤ u - v := by rw [he]; simp only [u, v]; linarith
      nlinarith [sq_nonneg (u + v), mul_le_mul huv huv (by linarith) (by linarith)]
  refine ⟨hW, hpt, fun hint => ?_⟩
  -- measurability of e
  have hηT : Measurable fun x => η x (T x) := by
    have h1 : Measurable fun p : X × Fin K => η p.1 p.2 :=
      measurable_from_prod_countable_left (f := fun p : X × Fin K => η p.1 p.2) fun c => hηm c
    exact h1.comp (measurable_id.prodMk hTm)
  have hsupm : Measurable fun x => univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) := by
    have := Finset.measurable_sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩ : (univ : Finset (Fin K)).Nonempty)
      (f := fun c x => η x c) (fun c _ => hηm c)
    convert this using 1
    funext x; rw [Finset.sup'_apply]
  have hem : Measurable e := hsupm.sub hηT
  have hle1 : ∀ x, e x ≤ 1 := by
    intro x
    have h1 : univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) ≤ 1 :=
      sup'_le _ _ fun c _ => by
        rw [← hη1 x]
        exact single_le_sum (f := η x) (fun c _ => hη0 x c) (mem_univ c)
    have := hη0 x (T x)
    simp only [e]; linarith
  have hei : Integrable e μ := by
    refine (integrable_const (1 : ℝ)).mono' hem.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x).1]; exact hle1 x
  have he2i : Integrable (fun x => e x ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hem.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := (hpt x).1; have := hle1 x; nlinarith
  set E := ∫ x, e x ∂μ with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => (hpt x).1
  -- variance inequality
  have hvar : E ^ 2 ≤ ∫ x, e x ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ x, (e x - E) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : ∫ x, (e x - E) ^ 2 ∂μ = ∫ x, e x ^ 2 ∂μ - E ^ 2 := by
      have : (fun x => (e x - E) ^ 2) = fun x => e x ^ 2 - (2 * E * e x - E ^ 2) := by
        funext x; ring
      have i1 : Integrable (fun x => 2 * E * e x - E ^ 2) μ :=
        (hei.const_mul (2 * E)).sub (integrable_const _)
      rw [this, integral_sub he2i i1,
        integral_sub (hei.const_mul (2 * E)) (integrable_const _), integral_const_mul,
        integral_const]
      simp [← hE]; ring
    linarith
  have h2 : ∫ x, e x ^ 2 ∂μ ≤ (∫ x, ΔW x ∂μ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← integral_mul_const]
    exact integral_mono (he2i.mul_const 2) hint fun x => by
      have := (hpt x).2; simp only; linarith
  calc E = Real.sqrt (E ^ 2) := (Real.sqrt_sq hE0).symm
    _ ≤ Real.sqrt ((∫ x, ΔW x ∂μ) / 2) := Real.sqrt_le_sqrt (hvar.trans h2)
