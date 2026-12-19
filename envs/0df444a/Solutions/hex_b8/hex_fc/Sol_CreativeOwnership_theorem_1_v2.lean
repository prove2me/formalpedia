-- Prove2me | solution 1 for CreativeOwnership.theorem_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:30.714574+00:00
-- url     : https://prove2.me/submissions/3f25e311-4005-42d9-915a-505f6e8559ac

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Theorems.hex_1e.hex_34.Thm_CreativeOwnership_hull_leave_one_out
open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise

namespace CreativeOwnership.T1Aux
open CreativeOwnership

lemma g_convexHull_eq {d : ℕ} (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (C : Set (Creation d)) : g (convexHull ℝ C) = g C := by
  apply le_antisymm
  · have h1 : convexHull ℝ C ⊆ g C := convexHull_min (g.le_closure C) (hconv C)
    have := g.monotone h1
    simpa using this
  · exact g.monotone (subset_convexHull ℝ C)

lemma ratio_bounds {d : ℕ} (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (C : Set (Creation d)) (ε δ : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (h0 : (0 : Creation d) ∈ convexHull ℝ C)
    (hulsC : (1 - ε) • g (convexHull ℝ C) ⊆ g ((1 - δ) • convexHull ℝ C))
    (hloo : ∀ c ∈ C, (1 - δ) • convexHull ℝ C ⊆ convexHull ℝ (C \ {c}))
    (hpos : volume (g C) ≠ 0) (hfin : volume (g C) ≠ ⊤) :
    ENNReal.ofReal ((1 - ε) ^ d) ≤ permissibleRatio g C ∧ permissibleRatio g C ≤ 1 := by
  have hCne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at h0
  obtain ⟨c0, hc0⟩ := hCne
  -- g((1-δ) K) ⊆ p_g(C)
  have hsub : g ((1 - δ) • convexHull ℝ C) ⊆ permissibleSet g C := by
    refine Set.subset_inter ?_ ?_
    · calc g ((1 - δ) • convexHull ℝ C) ⊆ g (convexHull ℝ (C \ {c0})) := g.monotone (hloo c0 hc0)
        _ = g (C \ {c0}) := g_convexHull_eq g hconv _
        _ ⊆ g C := g.monotone Set.sdiff_subset
    · refine Set.subset_iInter₂ fun c hc => ?_
      calc g ((1 - δ) • convexHull ℝ C) ⊆ g (convexHull ℝ (C \ {c})) := g.monotone (hloo c hc)
        _ = g (C \ {c}) := g_convexHull_eq g hconv _
  have hp_le : permissibleSet g C ⊆ g C := Set.inter_subset_left
  rw [g_convexHull_eq g hconv] at hulsC
  have hvol : volume ((1 - ε) • g C) = ENNReal.ofReal ((1 - ε) ^ d) * volume (g C) := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
    congr 2
    rw [abs_of_nonneg]
    exact pow_nonneg (by linarith [hε.2]) _
  constructor
  · unfold permissibleRatio
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin), ← hvol]
    exact measure_mono (hulsC.trans hsub)
  · unfold permissibleRatio
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono hp_le)

theorem t1v2_aux {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ C : Set (Creation d), (0 : Creation d) ∈ C →
      (1 - ε) • g C ⊆ g ((1 - δ) • C)) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => permissibleRatio g (corpus X n ω)) atTop (𝓝 1) := by
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with hεdef
  have hε : ∀ m, ε m ∈ Set.Ioo (0 : ℝ) 1 := by
    intro m
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    refine ⟨by simp only [hεdef]; positivity, ?_⟩
    simp only [hεdef]
    rw [div_lt_one h2]; linarith [Nat.cast_nonneg (α := ℝ) m]
  choose δ hδ hδC using fun m => huls (ε m) (hε m)
  have hA : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop,
      (0 : Creation d) ∈ convexHull ℝ (corpus X n ω) ∧
      0 < volume (convexHull ℝ (corpus X n ω)) ∧
      ∀ c ∈ corpus X n ω, (1 - δ m) • convexHull ℝ (corpus X n ω) ⊆
        convexHull ℝ (corpus X n ω \ {c}) :=
    ae_all_iff.2 fun m => CreativeOwnership.hull_leave_one_out hd P X hX hult (δ m) (hδ m)
  filter_upwards [hA] with ω hω
  have hbd : ∀ m : ℕ, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - ε m) ^ d) ≤ permissibleRatio g (corpus X n ω) ∧
        permissibleRatio g (corpus X n ω) ≤ 1 := by
    intro m
    filter_upwards [hω m] with n ⟨h0, hvol, hloo⟩
    have hKg : convexHull ℝ (corpus X n ω) ⊆ g (corpus X n ω) :=
      convexHull_min (g.le_closure _) (hconv _)
    refine ratio_bounds g hconv (corpus X n ω) (ε m) (δ m) (hε m) h0
      (hδC m _ h0) hloo ?_ ?_
    · exact (lt_of_lt_of_le hvol (measure_mono hKg)).ne'
    · exact hfin _ ((Set.finite_Iio n).image _)
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - ε m) ^ d)) atTop (𝓝 1) := by
    have h1 : Tendsto ε atTop (𝓝 0) := by
      simp only [hεdef]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun m => (1 - ε m) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
      (tendsto_const_nhds.sub h1).pow d
    rw [sub_zero, one_pow] at h2
    have := (ENNReal.tendsto_ofReal h2)
    rwa [ENNReal.ofReal_one] at this
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    filter_upwards [hbd m] with n hn
    exact lt_of_lt_of_le hm hn.1
  · intro a ha
    filter_upwards [hbd 0] with n hn
    exact lt_of_le_of_lt hn.2 ha

end CreativeOwnership.T1Aux

open CreativeOwnership in
theorem solution {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ C : Set (Creation d), (0 : Creation d) ∈ C →
      (1 - ε) • g C ⊆ g ((1 - δ) • C)) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => permissibleRatio g (corpus X n ω)) atTop (𝓝 1) :=
  CreativeOwnership.T1Aux.t1v2_aux hd g hconv huls hfin P X hX hult
