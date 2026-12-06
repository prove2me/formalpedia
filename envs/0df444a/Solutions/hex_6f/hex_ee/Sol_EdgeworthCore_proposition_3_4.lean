-- Prove2me | solution 1 for EdgeworthCore.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:03.053928+00:00
-- url     : https://prove2.me/submissions/5db19987-7520-4313-8345-8082f71c3f4d

import Mathlib
import Definitions.hex_c2.hex_cb.Def_EdgeworthCore_Model

open EdgeworthCore Filter Topology

theorem solution {ℓ : ℕ} (C : Set (Bundle ℓ)) (hC : Convex ℝ C) (u : Bundle ℓ → ℝ)
    (hu : ContDiffOn ℝ 1 u C) (hconc : ConcaveOn ℝ C u) (x w : Bundle ℓ) (hx : x ∈ C)
    (hw : w ∈ C) (hgrad : fderivWithin ℝ u C x x < fderivWithin ℝ u C x w) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ u x ≤ u ((1 - μ) • x + μ • w) := by
  set L := fderivWithin ℝ u C x
  have hd : HasFDerivWithinAt u L C x :=
    ((hu.differentiableOn one_ne_zero) x hx).hasFDerivWithinAt
  let γ : ℝ → Bundle ℓ := fun μ => x + μ • (w - x)
  have hγ : HasDerivWithinAt γ (w - x) (Set.Ioc 0 1) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).smul_const (w - x)).const_add x).hasDerivWithinAt
      (s := Set.Ioc 0 1)
    simpa only [id, one_smul] using h
  have hmaps : Set.MapsTo γ (Set.Ioc 0 1) C := fun μ hμ =>
    hC.add_smul_sub_mem hx hw ⟨hμ.1.le, hμ.2⟩
  have hγ0 : γ 0 = x := by simp [γ]
  have hcomp : HasDerivWithinAt (u ∘ γ) (L (w - x)) (Set.Ioc 0 1) 0 := by
    rw [← hγ0] at hd
    exact hd.comp_hasDerivWithinAt 0 hγ hmaps
  have hpos : 0 < L (w - x) := by rw [map_sub]; linarith
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hcomp
  have hev := hcomp.eventually (lt_mem_nhds hpos)
  have : (𝓝[Set.Ioc (0:ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨μ, hμs, hμ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨μ, hμ.1, hμ.2, ?_⟩
  rw [slope_def_field] at hμs
  have hμpos := hμ.1
  have : 0 < (u ∘ γ) μ - (u ∘ γ) 0 := by
    have := (div_pos_iff.mp hμs)
    rcases this with h | h
    · simpa using h.1
    · linarith [h.2]
  have he : (1 - μ) • x + μ • w = γ μ := by
    simp only [γ, smul_sub, sub_smul, one_smul]; abel
  rw [he]; simp only [Function.comp, hγ0] at this; linarith
