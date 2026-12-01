-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_2_v2_excursion_tail_limits
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:15:20.219645+00:00
-- url     : https://prove2.me/submissions/08bc46d1-efca-4a2c-99b6-8815f107e83d

import Mathlib
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (n : Measure ℝ)
    (hfin : ∀ h : ℝ, 0 < h → n (Set.Ici h) < ⊤) :
    ∀ x : ℝ, 0 < x →
      Tendsto (fun t : ℝ => (n (Set.Ici t)).toReal)
        (𝓝[<] x) (𝓝 ((n (Set.Ici x)).toReal)) ∧
      Tendsto (fun t : ℝ => (n (Set.Ici t)).toReal)
        (𝓝[>] x) (𝓝 ((n (Set.Ioi x)).toReal)) := by
  intro x hx
  have hx2 : 0 < x / 2 := by linarith
  have hB : n (Ici (x/2)) ≠ ⊤ := (hfin _ hx2).ne
  constructor
  · -- left limit via reflection
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] x) (𝓝[>] (-x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (fun t (ht : t < x) => show -x < -t by linarith)⟩
    have hlim := tendsto_measure_biInter_gt (μ := n) (a := -x) (s := fun u : ℝ => Ici (-u))
      (fun r _ => measurableSet_Ici.nullMeasurableSet)
      (fun i j _ hij => Ici_subset_Ici.mpr (by linarith))
      ⟨-(x/2), by linarith, by simpa using hB⟩
    have hI : (⋂ r > -x, Ici (-r)) = Ici x := by
      ext y
      simp only [mem_iInter, mem_Ici]
      constructor
      · intro h
        by_contra hy
        push_neg at hy
        have := h (-((x + y) / 2)) (by linarith)
        linarith
      · intro hy r hr; linarith
    rw [hI] at hlim
    have hfx : n (Ici x) ≠ ⊤ := (hfin x hx).ne
    have := (ENNReal.tendsto_toReal hfx).comp (hlim.comp hneg)
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp [Function.comp]
  · -- right limit via complement in Ici (x/2)
    have hlim := tendsto_measure_biInter_gt (μ := n) (a := x) (s := fun u : ℝ => Ico (x/2) u)
      (fun r _ => measurableSet_Ico.nullMeasurableSet)
      (fun i j _ hij => Ico_subset_Ico le_rfl hij)
      ⟨x + 1, by linarith, by
        exact ne_top_of_le_ne_top hB (measure_mono Ico_subset_Ici_self)⟩
    have hI : (⋂ r > x, Ico (x/2) r) = Icc (x/2) x := by
      ext y
      simp only [mem_iInter, mem_Ico, mem_Icc]
      constructor
      · intro h
        refine ⟨(h (x+1) (by linarith)).1, ?_⟩
        by_contra hy
        push_neg at hy
        have := (h ((x + y) / 2) (by linarith)).2
        linarith
      · intro hy r hr; exact ⟨hy.1, by linarith [hy.2]⟩
    rw [hI] at hlim
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := n (Ici (x/2)))) hlim (Or.inl hB)
    have hIoi : n (Ici (x/2)) - n (Icc (x/2) x) = n (Ioi x) := by
      rw [← measure_diff Icc_subset_Ici_self measurableSet_Icc.nullMeasurableSet
        (ne_top_of_le_ne_top hB (measure_mono Icc_subset_Ici_self))]
      congr 1
      ext y; simp only [mem_diff, mem_Ici, mem_Icc, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; by_contra hy; push_neg at hy; exact h2 ⟨h1, hy⟩
      · intro hy; exact ⟨by linarith, fun h => by linarith [h.2]⟩
    rw [hIoi] at hsub
    have hfx : n (Ioi x) ≠ ⊤ :=
      ne_top_of_le_ne_top hB (measure_mono (Ioi_subset_Ici (by linarith)))
    have hEq : ∀ᶠ t in 𝓝[>] x, n (Ici (x/2)) - n (Ico (x/2) t) = n (Ici t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
      rw [← measure_diff Ico_subset_Ici_self measurableSet_Ico.nullMeasurableSet
        (ne_top_of_le_ne_top hB (measure_mono Ico_subset_Ici_self))]
      congr 1
      ext y; simp only [mem_diff, mem_Ici, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; by_contra hy; push_neg at hy; exact h2 ⟨h1, hy⟩
      · intro hy; exact ⟨by linarith, fun h => by linarith [h.2]⟩
    have := (ENNReal.tendsto_toReal hfx).comp (hsub.congr' hEq)
    exact this
