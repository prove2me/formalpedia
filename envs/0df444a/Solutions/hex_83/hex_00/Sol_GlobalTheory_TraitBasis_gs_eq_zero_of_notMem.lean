-- Prove2me | solution 1 for GlobalTheory.TraitBasis.gs_eq_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:28.497664+00:00
-- url     : https://prove2.me/submissions/1611fecd-57a2-4590-ab62-2db9d44c27f2

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
import Theorems.hex_ad.hex_cb.Thm_GlobalTheory_TraitBasis_toStk_valF_eq_gs
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GenericSectionBasis
open GlobalTheory GlobalTheory.TraitBasis
namespace GlobalTheory.TraitBasis
theorem _root_.solution {F : Type} [Field F] {X : Scheme.{0}} (x : Sp F ⟶ X) (U : X.Opens) (z : Sp F)
    (h : x z ∈ U) (a : Γ(X, U)) (ha : x z ∉ X.basicOpen a) : gs x z U a = 0 := by
  by_cases h0 : valF x U a = 0
  · rw [← toStk_valF_eq_gs x U z h, h0, map_zero]
  · refine (ha ?_).elim
    have u : IsUnit (gs x z U a) := by
      rw [← toStk_valF_eq_gs x U z h]; exact (IsUnit.mk0 _ h0).map _
    rw [gs_stalkMap x z U h, isUnit_map_iff, gs_eq (𝟙 X) (x z) U h] at u
    exact (X.mem_basicOpen a (x z) h).2 u
end GlobalTheory.TraitBasis
