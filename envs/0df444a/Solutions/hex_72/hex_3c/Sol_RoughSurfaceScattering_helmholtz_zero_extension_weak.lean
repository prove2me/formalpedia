-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_zero_extension_weak
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:00:50.502433+00:00
-- url     : https://prove2.me/submissions/7e4ab36b-ae68-40e3-a9df-49504dbc6d53

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_de.hex_c5.Thm_RoughSurfaceScattering_helmholtz_zero_extension_weak_identity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ContinuousOn (fun x : R2 => if c < x 1 then v x else 0) {x | x 1 < d} ∧
    ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ {x | x 1 < d} →
      ∫ x, (if c < x 1 then v x else 0) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := by
  refine ⟨?_, helmholtz_zero_extension_weak_identity k hk c d hcd v hv hH h0 h1⟩
  set S : Set R2 := {x | c < x 1 ∧ x 1 < d} with hS
  set w : R2 → ℂ := fun x => if c < x 1 then v x else 0 with hw
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hSo : IsOpen S := (isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)
  intro x hx
  have hxd : x 1 < d := hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy c (x 1) with hlt | heq | hgt
  · -- inside the slab
    have hxS : x ∈ S := ⟨hlt, hxd⟩
    have hvc : ContinuousAt v x := hv.continuousOn.continuousAt (hSo.mem_nhds hxS)
    refine hvc.congr ?_
    filter_upwards [(isOpen_lt continuous_const c1).mem_nhds hlt] with y hy
    simp only [hw, if_pos (show c < y 1 from hy)]
  · -- on the line `x₂ = c`
    have hxpt : x = pt (x 0) c := by
      ext i; fin_cases i <;> simp [pt, heq]
    have hw0 : w x = 0 := by simp only [hw, heq, lt_irrefl, if_false]
    show Tendsto w (𝓝 x) (𝓝 (w x))
    rw [hw0, ← nhdsWithin_univ, ← Set.union_compl_self S, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · have := h0 (x 0)
      rw [← hxpt] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hw, if_pos hy.1]
    · refine tendsto_const_nhds.congr' ?_
      have hU : {y : R2 | y 1 < d} ∈ 𝓝 x := (isOpen_lt c1 continuous_const).mem_nhds hxd
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyd
      have hyc : ¬ c < y 1 := fun h => hy ⟨h, hyd⟩
      simp only [hw, if_neg hyc]
  · -- below the line
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds hgt] with y hy
    have hyc : ¬ c < y 1 := not_lt.2 (le_of_lt hy)
    simp only [hw, if_neg hyc]
