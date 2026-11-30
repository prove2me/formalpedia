-- Prove2me | solution 1 for OnlineSteinitz.Reduction.pi_rank_chain_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:19.303178+00:00
-- url     : https://prove2.me/submissions/0fc70453-afae-46ae-902f-205f694c13bb

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators

namespace OnlineSteinitz.Reduction.ProbAux

theorem peel {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (F : (ι → Ω) → ENNReal)
    (hF : Measurable F) (w : ι) :
    ∫⁻ η, F η ∂(Measure.pi μ) =
      ∫⁻ η, (∫⁻ t, F (Function.update η w t) ∂(μ w)) ∂(Measure.pi μ) := by
  set G : (ι → Ω) → ENNReal := fun η => ∫⁻ t, F (Function.update η w t) ∂(μ w) with hGdef
  have hG : (∫⋯∫⁻_{w}, F ∂μ) = G := lmarginal_singleton F w
  have hGm : Measurable G := by rw [← hG]; exact hF.lmarginal μ
  have hGw : ∀ η t, G (Function.update η w t) = G η := by
    intro η t; rw [← hG]; exact lmarginal_update_of_mem μ (Finset.mem_singleton_self w) F η t
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ w)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  let η0 : ι → Ω := fun _ => Classical.arbitrary Ω
  have hw : w ∈ (Finset.univ : Finset ι) := Finset.mem_univ w
  rw [lintegral_eq_lmarginal_univ η0, lintegral_eq_lmarginal_univ η0,
    lmarginal_erase' F hF hw, lmarginal_erase' G hGm hw]
  congr 1
  funext x
  simp only [hGw, lintegral_const, measure_univ, mul_one]
  rfl

theorem chain {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (ρ : ι → ℕ)
    (g : ι → (ι → Ω) → ENNReal) (c : ι → ENNReal) (S : Finset ι) :
    ∀ (H : (ι → Ω) → ENNReal), Measurable H →
    (∀ η η' : ι → Ω, (∀ x, x ∉ S → η x = η' x) → H η = H η') →
    (∀ u ∈ S, Measurable (g u)) →
    (∀ u ∈ S, ∀ η η' : ι → Ω, (∀ x, (x = u ∨ ρ u < ρ x) → η x = η' x) → g u η = g u η') →
    (∀ u ∈ S, ∀ η : ι → Ω, ∫⁻ t, g u (Function.update η u t) ∂(μ u) ≤ c u) →
    ∫⁻ η, H η * ∏ u ∈ S, g u η ∂(Measure.pi μ) ≤ (∏ u ∈ S, c u) * ∫⁻ η, H η ∂(Measure.pi μ) := by
  induction S using Finset.induction_on_min_value ρ with
  | empty => intro H _ _ _ _ _; simp
  | insert a s ha hmin ih =>
    intro H hH hHdep hmeas hdep hbound
    have hga := hmeas a (Finset.mem_insert_self a s)
    have hgs : ∀ u ∈ s, Measurable (g u) := fun u hu => hmeas u (Finset.mem_insert_of_mem hu)
    set A : (ι → Ω) → ENNReal := fun η => H η * ∏ u ∈ s, g u η with hA
    have hAm : Measurable A := hH.mul (Finset.measurable_prod _ (fun u hu => hgs u hu))
    have hAupd : ∀ η t, A (Function.update η a t) = A η := by
      intro η t
      simp only [hA]
      congr 1
      · apply hHdep
        intro x hx
        rw [Function.update_of_ne]
        intro hxa; exact hx (hxa ▸ Finset.mem_insert_self a s)
      · apply Finset.prod_congr rfl
        intro u hu
        apply hdep u (Finset.mem_insert_of_mem hu)
        intro x hx
        rw [Function.update_of_ne]
        rintro rfl
        rcases hx with h | h
        · exact ha (h ▸ hu)
        · exact absurd (hmin u hu) (not_le.mpr h)
    have heq : ∀ η, H η * ∏ u ∈ insert a s, g u η = A η * g a η := by
      intro η; simp only [hA, Finset.prod_insert ha]; ring
    calc ∫⁻ η, H η * ∏ u ∈ insert a s, g u η ∂(Measure.pi μ)
        = ∫⁻ η, A η * g a η ∂(Measure.pi μ) := by simp_rw [heq]
      _ = ∫⁻ η, (∫⁻ t, A (Function.update η a t) * g a (Function.update η a t) ∂(μ a))
            ∂(Measure.pi μ) := peel μ _ (hAm.mul hga) a
      _ = ∫⁻ η, A η * (∫⁻ t, g a (Function.update η a t) ∂(μ a)) ∂(Measure.pi μ) := by
          congr 1; funext η; simp_rw [hAupd]
          exact lintegral_const_mul _ (hga.comp (measurable_update η))
      _ ≤ ∫⁻ η, A η * c a ∂(Measure.pi μ) := by
          apply lintegral_mono; intro η
          exact mul_le_mul_right (hbound a (Finset.mem_insert_self a s) η) _
      _ = (∫⁻ η, A η ∂(Measure.pi μ)) * c a := lintegral_mul_const _ hAm
      _ ≤ ((∏ u ∈ s, c u) * ∫⁻ η, H η ∂(Measure.pi μ)) * c a := by
          gcongr
          apply ih H hH
          · intro η η' h; apply hHdep; intro x hx; exact h x (fun hxs => hx (Finset.mem_insert_of_mem hxs))
          · exact hgs
          · intro u hu; exact hdep u (Finset.mem_insert_of_mem hu)
          · intro u hu; exact hbound u (Finset.mem_insert_of_mem hu)
      _ = (∏ u ∈ insert a s, c u) * ∫⁻ η, H η ∂(Measure.pi μ) := by
          rw [Finset.prod_insert ha]; ring

end OnlineSteinitz.Reduction.ProbAux

open OnlineSteinitz.Reduction

theorem solution {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (ρ : ι → ℕ) (S : Finset ι)
    (H : (ι → Ω) → ENNReal) (g : ι → (ι → Ω) → ENNReal) (c : ι → ENNReal)
    (hH : Measurable H) (hHdep : ∀ η η' : ι → Ω, (∀ x, x ∉ S → η x = η' x) → H η = H η')
    (hmeas : ∀ u ∈ S, Measurable (g u))
    (hdep : ∀ u ∈ S, ∀ η η' : ι → Ω, (∀ x, (x = u ∨ ρ u < ρ x) → η x = η' x) → g u η = g u η')
    (hbound : ∀ u ∈ S, ∀ η : ι → Ω, ∫⁻ t, g u (Function.update η u t) ∂(μ u) ≤ c u) :
    ∫⁻ η, H η * ∏ u ∈ S, g u η ∂(Measure.pi μ) ≤ (∏ u ∈ S, c u) * ∫⁻ η, H η ∂(Measure.pi μ) :=
  OnlineSteinitz.Reduction.ProbAux.chain μ ρ g c S H hH hHdep hmeas hdep hbound
