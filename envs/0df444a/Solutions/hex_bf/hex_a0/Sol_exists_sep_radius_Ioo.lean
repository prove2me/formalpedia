-- Prove2me | solution 1 for exists_sep_radius_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:59.419231+00:00
-- url     : https://prove2.me/submissions/62d1eed2-f767-480f-a7d4-096053b07466

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution {s : Finset ℝ} {a b : ℝ} (hs : ↑s ⊆ Ioo a b) :
    ∃ h₀ > 0, (∀ t ∈ s, Icc (t - h₀) (t + h₀) ⊆ Ioo a b) ∧
      ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → 2 * h₀ < |t - t'| := by
  have h1 : ∀ t ∈ s, ∀ᶠ h in 𝓝[>] (0 : ℝ), Icc (t - h) (t + h) ⊆ Ioo a b := by
    intro t ht
    obtain ⟨h0, hb⟩ := hs ht
    have : ∀ᶠ h in 𝓝 (0 : ℝ), h < min (t - a) (b - t) :=
      eventually_lt_nhds (lt_min (by linarith) (by linarith))
    filter_upwards [nhdsWithin_le_nhds this] with h hh
    intro x hx
    exact ⟨by linarith [hx.1, min_le_left (t - a) (b - t)],
      by linarith [hx.2, min_le_right (t - a) (b - t)]⟩
  have h2 : ∀ p ∈ s ×ˢ s, ∀ᶠ h in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 → 2 * h < |p.1 - p.2| := by
    intro p _
    by_cases hne : p.1 = p.2
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have hpos : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hne)
      have : ∀ᶠ h in 𝓝 (0 : ℝ), h < |p.1 - p.2| / 2 := eventually_lt_nhds (half_pos hpos)
      filter_upwards [nhdsWithin_le_nhds this] with h hh _
      linarith
  have h3 := (Filter.eventually_all_finset s).2 h1
  have h4 := (Filter.eventually_all_finset (s ×ˢ s)).2 h2
  obtain ⟨h, ⟨hA, hB⟩, hpos⟩ := ((h3.and h4).and eventually_mem_nhdsWithin).exists
  exact ⟨h, hpos, hA, fun t ht t' ht' hne => hB (t, t') (Finset.mem_product.2 ⟨ht, ht'⟩) hne⟩
