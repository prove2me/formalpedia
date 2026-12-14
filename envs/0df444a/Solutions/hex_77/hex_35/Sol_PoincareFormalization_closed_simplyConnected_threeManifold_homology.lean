-- Prove2me | solution 1 for PoincareFormalization.closed_simplyConnected_threeManifold_homology
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T03:24:11.993269+00:00
-- url     : https://prove2.me/submissions/fb95b8a6-aef8-43b5-97e9-a1f977d4adef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Theorems.hex_07.hex_f3.Thm_SP4Homology_isZero_H_one_of_simplyConnected
import Theorems.hex_c1.hex_c0.Thm_PoincareFormalization_closed_simplyConnected_manifold_top_homology
import Theorems.hex_da.hex_7c.Thm_PoincareFormalization_closed_simplyConnected_manifold_codim_one_homology

set_option autoImplicit false

open CategoryTheory Limits

lemma isZero_dual_of_isZero (A : ModuleCat.{0} ℤ) (hA : IsZero A) :
    IsZero (ModuleCat.of ℤ (A →ₗ[ℤ] ℤ)) := by
  have hsubA : Subsingleton A := (ModuleCat.isZero_iff_subsingleton).mp hA
  have hsubDual : Subsingleton (A →ₗ[ℤ] ℤ) :=
    ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact (ModuleCat.isZero_iff_subsingleton).mpr hsubDual

theorem solution
    (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] [CompactSpace M] :
    (∀ k : ℕ, k ≠ 0 → k ≠ 3 → IsZero (SP4Homology.H k M)) ∧
      Nonempty (SP4Homology.H 3 M ≅ ModuleCat.of ℤ ℤ) := by
  have h1 : IsZero (SP4Homology.H 1 M) :=
    SP4Homology.isZero_H_one_of_simplyConnected M
  obtain ⟨hTop, hHigh⟩ :=
    PoincareFormalization.closed_simplyConnected_manifold_top_homology 3 (by decide) M
  obtain ⟨isoCodim1⟩ :=
    PoincareFormalization.closed_simplyConnected_manifold_codim_one_homology 3 (by decide) M
  have hDualZero : IsZero (ModuleCat.of ℤ (SP4Homology.H 1 M →ₗ[ℤ] ℤ)) :=
    isZero_dual_of_isZero (SP4Homology.H 1 M) h1
  have h2 : IsZero (SP4Homology.H 2 M) :=
    IsZero.of_iso hDualZero isoCodim1
  refine ⟨fun k hk0 hk3 => ?_, hTop⟩
  by_cases hk1 : k = 1
  · subst hk1; exact h1
  · by_cases hk2 : k = 2
    · subst hk2; exact h2
    · exact hHigh k (by omega)
