-- Prove2me | solution 1 for EdenVerified.s08_radial_regions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:58:30.888554+00:00
-- url     : https://prove2.me/submissions/95777b96-ebef-4c15-a6df-27857441f85d

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
import Theorems.hex_33.hex_94.Thm_Eden_evolution_image_innerRadialRegion
import Theorems.hex_ae.hex_ab.Thm_Eden_evolution_image_outerRadialRegion
import Theorems.hex_39.hex_3a.Thm_Eden_evolution_image_unitRadialLevel
import Theorems.hex_63.hex_a9.Thm_Eden_innerRadialRegion_nonempty
import Theorems.hex_38.hex_ca.Thm_Eden_isOpen_innerRadialRegion
import Theorems.hex_d2.hex_bd.Thm_Eden_isOpen_outerRadialRegion
import Theorems.hex_10.hex_c3.Thm_Eden_outerRadialRegion_nonempty
import Theorems.hex_e7.hex_24.Thm_Eden_radialRegions_disjoint


set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
namespace EdenVerified
theorem _root_.solution (c : ℝ) :
    innerRadialRegion.Nonempty ∧ outerRadialRegion.Nonempty ∧
    Disjoint innerRadialRegion outerRadialRegion ∧
    IsOpen {p : attractor | (p : PhaseSpace) ∈ innerRadialRegion} ∧
    IsOpen {p : attractor | (p : PhaseSpace) ∈ outerRadialRegion} ∧
    (∀ t : ℝ, 0 ≤ t → evolution c t '' innerRadialRegion = innerRadialRegion ∧
      evolution c t '' outerRadialRegion = outerRadialRegion ∧
      evolution c t '' unitRadialLevel = unitRadialLevel) :=
  ⟨innerRadialRegion_nonempty, outerRadialRegion_nonempty, radialRegions_disjoint,
    isOpen_innerRadialRegion, isOpen_outerRadialRegion,
    fun t ht => ⟨evolution_image_innerRadialRegion c ht,
      evolution_image_outerRadialRegion c ht, evolution_image_unitRadialLevel c ht⟩⟩
end EdenVerified
