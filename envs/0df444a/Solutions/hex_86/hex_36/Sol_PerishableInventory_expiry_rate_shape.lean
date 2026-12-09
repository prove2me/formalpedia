-- Prove2me | solution 1 for PerishableInventory.expiry_rate_shape
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:02:39.434367+00:00
-- url     : https://prove2.me/submissions/a36ac237-ee8a-43b3-9185-bba7b5cf3465

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace ExpiryRateAux

lemma pack_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    ∀ n, 0 ≤ packing m n d (fun _ => s) := by
  obtain ⟨h0, hrec, -⟩ := packing_recursion m hm d
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [h0 _ n hn]
    · rw [hrec _ n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

lemma pack_upper {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    ∀ n, packing m n d (fun _ => s) ≤
      ∑ i ∈ Finset.range n, max 0 (windowSurplus m d (fun _ => s) i) := by
  obtain ⟨h0, hrec, -⟩ := packing_recursion m hm d
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hnn : ∀ k, 0 ≤ ∑ i ∈ Finset.range k, max 0 (windowSurplus m d (fun _ => s) i) :=
      fun k => Finset.sum_nonneg fun i _ => le_max_left _ _
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [h0 _ n hn]; exact hnn n
    · rw [hrec _ n hn]
      have hsub : ∀ k ≤ n, ∑ i ∈ Finset.range k, max 0 (windowSurplus m d (fun _ => s) i) ≤
          ∑ i ∈ Finset.range n, max 0 (windowSurplus m d (fun _ => s) i) := fun k hk =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun i _ _ => le_max_left _ _)
      apply max_le
      · exact (ih (n - 1) (by omega)).trans (hsub _ (by omega))
      · have h1 := ih (n - m) (by omega)
        have h2 : ∑ i ∈ Finset.range (n - m + 1), max 0 (windowSurplus m d (fun _ => s) i) =
            ∑ i ∈ Finset.range (n - m), max 0 (windowSurplus m d (fun _ => s) i) +
              max 0 (windowSurplus m d (fun _ => s) (n - m)) := Finset.sum_range_succ _ _
        have h3 := hsub (n - m + 1) (by omega)
        have h4 := le_max_right 0 (windowSurplus m d (fun _ => s) (n - m))
        linarith

lemma pack_lip {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) {s s' : ℝ} (hss : s ≤ s') :
    ∀ n : ℕ, packing m n d (fun _ => s') ≤ packing m n d (fun _ => s) + (s' - s) * n / m := by
  obtain ⟨h0, hrec, -⟩ := packing_recursion m hm d
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m : ℝ) ≠ 0 := hm'.ne'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn]
      have : 0 ≤ (s' - s) * n / m :=
        div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hm'.le
      linarith
    · rw [hrec _ n hn, hrec _ n hn]
      have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - m) (by omega)
      have hws : windowSurplus m d (fun _ => s') (n - m) =
          windowSurplus m d (fun _ => s) (n - m) + (s' - s) := by
        simp only [windowSurplus]; ring
      have hc1 : (s' - s) * ((n - 1 : ℕ) : ℝ) / m ≤ (s' - s) * n / m := by
        apply div_le_div_of_nonneg_right _ hm'.le
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact_mod_cast Nat.sub_le n 1
      have hc2 : (s' - s) * ((n - m : ℕ) : ℝ) / m + (s' - s) = (s' - s) * n / m := by
        rw [Nat.cast_sub hn]; field_simp; ring
      rw [hws]
      have hA := le_max_left (packing m (n - 1) d (fun _ => s))
        (packing m (n - m) d (fun _ => s) + windowSurplus m d (fun _ => s) (n - m))
      have hB := le_max_right (packing m (n - 1) d (fun _ => s))
        (packing m (n - m) d (fun _ => s) + windowSurplus m d (fun _ => s) (n - m))
      apply max_le
      · linarith
      · linarith

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable (D k)) (s : ℝ) :
    ∀ n, Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).2.1 _ n hn
      rw [e]
      exact (ih (n - 1) (by omega)).max ((ih (n - m) (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ fun j _ => hD _)))

lemma pack_integrable {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k))
    (hDint : ∀ k, Integrable (D k) P) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) P := by
  refine Integrable.mono'
    (g := fun ω => ∑ i ∈ Finset.range n, (|s| + ∑ j ∈ Finset.range m, |D (i + j) ω|)) ?_
    (pack_meas hm D hD s n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  · exact integrable_finsetSum _ fun i _ =>
      (integrable_const _).add (integrable_finsetSum _ fun j _ => (hDint _).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (pack_nonneg hm _ s n)]
    refine (pack_upper hm _ s n).trans (Finset.sum_le_sum fun i _ => ?_)
    apply max_le (by positivity)
    simp only [windowSurplus]
    have h1 := Finset.abs_sum_le_sum_abs (fun j => D (i + j) ω) (Finset.range m)
    linarith [le_abs_self s, neg_le_abs (∑ j ∈ Finset.range m, D (i + j) ω)]

end ExpiryRateAux

open ExpiryRateAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ s, 0 ≤ s →
      Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
        atTop (nhds (W s))) :
    MonotoneOn W (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) W ∧
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → W s' - W s ≤ (s' - s) / m := by
  have hDm : ∀ k, Measurable (S.D k) := fun k => (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl
  have hDint : ∀ k, Integrable (S.D k) S.P := by
    intro k
    have h1 : Integrable id (S.P.map (S.D k)) := by rw [S.law k]; exact hint
    exact (integrable_map_measure h1.aestronglyMeasurable (hDm k).aemeasurable).1 h1
  have hInt : ∀ n s, Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s)) S.P :=
    fun n s => pack_integrable hm S.D hDm hDint s n
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- monotone
    intro s hs s' hs' hss
    have hEn : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n ≤
        (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s') ∂S.P) / n := by
      intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact integral_mono (hInt n s) (hInt n s') (fun ω =>
        ((packing_recursion m hm (fun k => S.D k ω)).2.2 n).2 (fun _ => hss))
    exact le_of_tendsto_of_tendsto' (hW s hs) (hW s' hs') hEn
  · -- convex
    refine ⟨convex_Ici 0, ?_⟩
    intro s hs s' hs' a b ha hb hab
    have hs0 : (0 : ℝ) ≤ s := hs
    have hs0' : (0 : ℝ) ≤ s' := hs'
    have hpos : 0 ≤ a * s + b * s' := add_nonneg (mul_nonneg ha hs0) (mul_nonneg hb hs0')
    have hpt : ∀ n ω, packing m n (fun k => S.D k ω) (fun _ => a * s + b * s') ≤
        a * packing m n (fun k => S.D k ω) (fun _ => s) +
          b * packing m n (fun k => S.D k ω) (fun _ => s') := by
      intro n ω
      have h1 := ((packing_recursion m hm (fun k => S.D k ω)).2.2 n).1.2
        (Set.mem_univ (fun _ : ℕ => s)) (Set.mem_univ (fun _ : ℕ => s')) ha hb hab
      have e : a • (fun _ : ℕ => s) + b • (fun _ : ℕ => s') = fun _ => a * s + b * s' := by
        funext i; simp [smul_eq_mul]
      rw [e] at h1
      exact h1
    have hEn : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => a * s + b * s') ∂S.P) / n ≤
        a * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n) +
          b * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s') ∂S.P) / n) := by
      intro n
      have h1 : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => a * s + b * s') ∂S.P ≤
          ∫ ω, (a * packing m n (fun k => S.D k ω) (fun _ => s) +
            b * packing m n (fun k => S.D k ω) (fun _ => s')) ∂S.P :=
        integral_mono (hInt n _) (((hInt n s).const_mul a).add ((hInt n s').const_mul b)) (hpt n)
      rw [integral_add ((hInt n s).const_mul a) ((hInt n s').const_mul b), integral_const_mul,
        integral_const_mul] at h1
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
    have hlim := ((hW s hs).const_mul a).add ((hW s' hs').const_mul b)
    have := le_of_tendsto_of_tendsto' (hW _ hpos) hlim hEn
    simpa [smul_eq_mul] using this
  · -- Lipschitz with constant 1/m
    intro s s' hs hss
    have hEn : ∀ᶠ n : ℕ in atTop,
        (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s') ∂S.P) / n -
          (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n ≤ (s' - s) / m := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h1 : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s') ∂S.P ≤
          ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s) + (s' - s) * n / m) ∂S.P :=
        integral_mono (hInt n s') ((hInt n s).add (integrable_const ((s' - s) * n / m)))
          (fun ω => pack_lip hm (fun k => S.D k ω) hss n)
      rw [integral_add (hInt n s) (integrable_const _), integral_const] at h1
      simp only [probReal_univ, smul_eq_mul, one_mul] at h1
      rw [← sub_div, div_le_iff₀ hnpos]
      have e : (s' - s) / m * n = (s' - s) * n / m := by ring
      rw [e]
      linarith
    exact le_of_tendsto ((hW s' (le_trans hs hss)).sub (hW s hs)) hEn
