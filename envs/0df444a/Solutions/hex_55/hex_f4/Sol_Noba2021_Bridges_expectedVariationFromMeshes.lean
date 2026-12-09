-- Prove2me | solution 1 for Noba2021.Bridges.expectedVariationFromMeshes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:50.511216+00:00
-- url     : https://prove2.me/submissions/61d8dea7-7ff1-48ff-beaf-5031709bd0f7

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (C : ℝ≥0∞)
    (Q : ℕ → ℝ≥0 → ℝ≥0) (u : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hQ : ∀ k, Monotone (Q k))
    (hu : ∀ k, Monotone (u k))
    (himage : ∀ k, Q k '' Icc 0 T = u k '' Iic (N k))
    (hU : ∀ k, u k (N k) ≤ T)
    (hlim : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T,
      Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)))
    (hm : ∀ s, Measurable (X s))
    (hed : ∀ s t : ℝ≥0, s ≤ t →
      (∫⁻ ω, edist (X s ω) (X t ω) ∂P) ≤ (↑(t-s) : ℝ≥0∞)*C) :
    (∫⁻ ω, eVariationOn (fun s => X s ω) (Icc 0 T) ∂P) ≤ (T : ℝ≥0∞)*C := by
  let G (k : ℕ) (ω : Ω) :=
    ∑ i ∈ Finset.range (N k), edist (X (u k i) ω) (X (u k (i+1)) ω)
  have he (ω : Ω) (k : ℕ) :
      eVariationOn (fun s => X (Q k s) ω) (Icc 0 T) = G k ω := by
    change eVariationOn ((fun s => X s ω) ∘ Q k) (Icc 0 T) = _
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ ((hQ k).monotoneOn (Icc 0 T)),himage,
      eVariationOn.image_range_of_monotone _ (hu k)]
  have hpt : ∀ᵐ ω ∂P, eVariationOn (fun s => X s ω) (Icc 0 T) ≤
      liminf (fun k => G k ω) atTop := by
    filter_upwards [hlim] with ω ho
    by_contra! hb0
    obtain ⟨b,hb1,hb⟩ := exists_between hb0
    have hh := eVariationOn.lowerSemicontinuous_aux (F := fun k s => X (Q k s) ω)
      (p := atTop) ho hb
    simp_rw [he] at hh
    exact hb1.not_ge (le_liminf_of_le (h := hh.mono (fun k hk => hk.le)))
  have hg (k : ℕ) : Measurable (G k) :=
    Finset.measurable_sum _ fun i _ => (hm _).edist (hm _)
  have hi (k : ℕ) : (∫⁻ ω, G k ω ∂P) ≤ (T : ℝ≥0∞)*C := by
    change (∫⁻ ω, ∑ i ∈ Finset.range (N k), edist (X (u k i) ω) (X (u k (i+1)) ω) ∂P) ≤ _
    rw [lintegral_finsetSum _ (fun i _ => (hm _).edist (hm _))]
    calc
      _ ≤ ∑ i ∈ Finset.range (N k), (↑(u k (i+1)-u k i) : ℝ≥0∞)*C :=
        Finset.sum_le_sum (fun i _ => hed _ _ (hu k (Nat.le_succ i)))
      _ = (↑(u k (N k)-u k 0) : ℝ≥0∞)*C := by
        rw [← Finset.sum_mul,← ENNReal.coe_finset_sum,Finset.sum_range_tsub (hu k)]
      _ ≤ _ := by
        gcongr
        exact (tsub_le_self).trans (hU k)
  exact (lintegral_mono_ae hpt).trans ((lintegral_liminf_le hg).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hi).frequently))
