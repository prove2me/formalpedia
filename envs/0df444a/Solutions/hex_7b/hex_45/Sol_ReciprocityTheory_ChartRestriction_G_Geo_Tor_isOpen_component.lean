-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.isOpen_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:53.429209+00:00
-- url     : https://prove2.me/submissions/be1eacbf-d233-4551-8b28-cdf34935f11f

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {X : Type} [TopologicalSpace X] [NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have key : (connectedComponent x)ᶜ =
      ⋃₀ {Z | Z ∈ irreducibleComponents X ∧ Disjoint Z (connectedComponent x)} := by
    ext y
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      rw [Set.disjoint_left]
      intro z hz hzx
      apply hy
      have hirr : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
      have hsub : irreducibleComponent y ⊆ connectedComponent z :=
        IsPreconnected.subset_connectedComponent (IsPreirreducible.isPreconnected hirr.2) hz
      rw [connectedComponent_eq hzx]
      exact hsub mem_irreducibleComponent
    · rintro ⟨Z, ⟨_, hdisj⟩, hyZ⟩ hyx
      exact Set.disjoint_left.mp hdisj hyZ hyx
  have hcl : IsClosed (connectedComponent x)ᶜ := by
    rw [key, Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion (hfin.subset fun Z hZ => hZ.1)
      fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  exact isClosed_compl_iff.mp hcl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
