-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_of_norm_one_fractionRing_dvr
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:25:36.591755+00:00
-- url     : https://prove2.me/submissions/16d64916-227c-4cb6-8e29-981e4a00514a

import Mathlib
import Definitions.hex_4c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfNormOneFractionRingDvr
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfNormOneFractionRingDvrStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000

theorem solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (C : Type) [NormedField C] [Algebra (FractionRing V) C], CExt V (IsLocalRing.maximalIdeal V) C → ∀ a : FractionRing V, ‖algebraMap (FractionRing V) C a‖ = 1 → ∃ u : Vˣ, a = algebraMap V (FractionRing V) u := by
  intro V _ _ _ C _ _ hC a ha
  have key : ∀ r : V, ‖algebraMap (FractionRing V) C (algebraMap V (FractionRing V) r)‖ = 1 → IsUnit r := by
    intro r hr
    by_contra hnu
    have hlt := hC.2 r ((IsLocalRing.mem_maximalIdeal r).mpr hnu)
    rw [hr] at hlt
    exact lt_irrefl _ hlt
  rcases ValuationRing.isInteger_or_isInteger V a with ⟨r, hr⟩ | ⟨s, hs⟩
  · rw [← hr] at ha
    obtain ⟨u, rfl⟩ := key r ha
    exact ⟨u, hr.symm⟩
  · have hs' : ‖algebraMap (FractionRing V) C (algebraMap V (FractionRing V) s)‖ = 1 := by
      rw [hs, map_inv₀, norm_inv, ha, inv_one]
    obtain ⟨u, rfl⟩ := key s hs'
    refine ⟨u⁻¹, ?_⟩
    rw [map_units_inv, hs, inv_inv]
