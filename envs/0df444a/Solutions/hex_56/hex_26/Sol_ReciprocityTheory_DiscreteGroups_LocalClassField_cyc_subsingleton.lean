-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.cyc_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:15.685007+00:00
-- url     : https://prove2.me/submissions/16f36edc-1a4c-4630-b8ea-13addbce8e05

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Theorems.hex_b9.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyc_odd
import Theorems.hex_49.hex_4f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyc_even
import Theorems.hex_c0.hex_d6.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_apply__3bfe05abd386

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {R : Type} [CommRing R] {C : Type} [Group C] [Fintype C] [TopologicalSpace C] [IsTopologicalGroup C] [DiscreteTopology C]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (M : TRep R C) (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hN : ∀ u, (∀ c, M.rho c u = u) → ∃ w, ∑ c, M.rho c w = u)
    (hD : ∀ u, ∑ c, M.rho c u = 0 → ∃ w, M.rho g w - w = u) (i : ℕ) (hi : 0 < i) :
    Subsingleton (M.H i) := by
  rcases Nat.even_or_odd i with h | h
  · obtain ⟨e⟩ := cyc_even M g hg i hi.ne' h
    have : Subsingleton (M.rho.invariants ⧸
        (LinearMap.range M.rho.norm).comap M.rho.invariants.subtype) := by
      rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
      rintro ⟨u, hu⟩ -
      obtain ⟨w, hw⟩ := hN u hu
      exact ⟨w, by rw [norm_apply', hw]; rfl⟩
    exact e.injective.subsingleton
  · obtain ⟨e⟩ := cyc_odd M g hg i h
    have : Subsingleton (LinearMap.ker M.rho.norm ⧸
        (LinearMap.range (M.rho g - LinearMap.id)).comap (LinearMap.ker M.rho.norm).subtype) := by
      rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
      rintro ⟨u, hu⟩ -
      obtain ⟨w, hw⟩ := hD u (by rw [← norm_apply']; exact hu)
      exact ⟨w, hw⟩
    exact e.injective.subsingleton
end ReciprocityTheory.DiscreteGroups.LocalClassField
