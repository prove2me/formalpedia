-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoUniformlyOn_of_dist_symplCoord_lt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T23:19:46.3813+00:00
-- url     : https://prove2.me/submissions/6b1650ed-5617-41fb-8b35-a52a54a1361a

import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Operations



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Closeness of the symplectization coordinates gives closeness of the maps. -/
theorem tendstoUniformlyOn_of_dist_symplCoord_lt_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (K' : Set ℂ) (hK' : IsCompact K')
    (u₀ : ℂ → V 1) (hu₀c : ContinuousOn u₀ K') (hu₀ne : ∀ w ∈ K', u₀ w ≠ 0) (u : ℕ → ℂ → V 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hclose : ∀ᶠ k in atTop, ∀ w ∈ K', u k w ≠ 0 ∧
      dist (symplCoord H (u k w)) (symplCoord H (u₀ w)) < η k) :
    TendstoUniformlyOn u u₀ atTop K' := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hsc : ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} := ha.prodMk hp
  have hinv : ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y :=
    fun y hy => ((hrep y hy).2).symm
  have hscu : ContinuousOn (fun w => symplCoord H (u₀ w)) K' :=
    hsc.continuousOn.comp hu₀c (fun w hw => hu₀ne w hw)
  have hT : IsCompact ((fun w => symplCoord H (u₀ w)) '' K') := hK'.image_of_continuousOn hscu
  have hT1 : IsCompact (cthickening 1 ((fun w => symplCoord H (u₀ w)) '' K')) := hT.cthickening
  have hΦ : UniformContinuousOn (fun x : ℝ × V 1 => Real.exp (2 * x.1) • x.2)
      (cthickening 1 ((fun w => symplCoord H (u₀ w)) '' K')) :=
    hT1.uniformContinuousOn_of_continuous (by fun_prop)
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuousOn_iff.1 hΦ e he
  have hηs : ∀ᶠ k in atTop, η k < min δ 1 := hη.eventually (gt_mem_nhds (lt_min hδ one_pos))
  filter_upwards [hηs, hclose] with k hk hck w hw
  obtain ⟨hne, hd⟩ := hck w hw
  have hx₀ : symplCoord H (u₀ w) ∈ cthickening 1 ((fun w => symplCoord H (u₀ w)) '' K') :=
    self_subset_cthickening _ ⟨w, hw, rfl⟩
  have hx : symplCoord H (u k w) ∈ cthickening 1 ((fun w => symplCoord H (u₀ w)) '' K') :=
    mem_cthickening_of_dist_le _ _ 1 _ ⟨w, hw, rfl⟩ (by linarith [min_le_right δ 1])
  have := hδΦ _ hx₀ _ hx (by rw [dist_comm]; linarith [min_le_left δ 1])
  rwa [hinv _ (hu₀ne w hw), hinv _ hne] at this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (K' : Set ℂ) (hK' : IsCompact K')
    (u₀ : ℂ → V 1) (hu₀c : ContinuousOn u₀ K') (hu₀ne : ∀ w ∈ K', u₀ w ≠ 0) (u : ℕ → ℂ → V 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hclose : ∀ᶠ k in atTop, ∀ w ∈ K', u k w ≠ 0 ∧
      dist (symplCoord H (u k w)) (symplCoord H (u₀ w)) < η k) :
    TendstoUniformlyOn u u₀ atTop K' :=
  tendstoUniformlyOn_of_dist_symplCoord_lt_aux H hH J hJ K' hK' u₀ hu₀c hu₀ne u η hη hclose
