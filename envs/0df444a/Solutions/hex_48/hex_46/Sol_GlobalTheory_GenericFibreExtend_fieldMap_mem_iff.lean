-- Prove2me | solution 1 for GlobalTheory.GenericFibreExtend.fieldMap_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:40.952056+00:00
-- url     : https://prove2.me/submissions/e265c20f-503c-4fcd-b9c3-7822c5088a3b

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRigidifiedExtensionOfGenericFibre
import Theorems.hex_3a.hex_59.Thm_GlobalTheory_GenericFibreExtend_fieldMap_germ
import Theorems.hex_c2.hex_26.Thm_GlobalTheory_GenericFibreExtend_exists_fieldMap_eq
import Theorems.hex_bc.hex_71.Thm_GlobalTheory_ExtendLineBundle_exists_section_of_mem
import Theorems.hex_20.hex_f1.Thm_GlobalTheory_ExtendLineBundle_germ_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ExtendLineBundle
noncomputable section
open GlobalTheory GlobalTheory.GenericFibreExtend
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
variable (j : Y ⟶ X) (hη : j (genericPoint Y) ⤳ genericPoint X)
namespace GlobalTheory.GenericFibreExtend
theorem _root_.solution [IsPreimmersion j] {y : Y} {t : X.functionField} :
    fieldMap j hη t ∈ localSubring y ↔ t ∈ localSubring (j y) := by
  constructor
  · intro h
    obtain ⟨t', ht', e⟩ := exists_fieldMap_eq j hη h
    rwa [← (fieldMap j hη).injective e]
  · intro h
    obtain ⟨U, hx, s, rfl⟩ := exists_section_of_mem h
    have hy : y ∈ j ⁻¹ᵁ U := hx
    rw [fieldMap_germ j hη _ (genericPoint_mem hy)]
    exact germ_mem hy _ _
end GlobalTheory.GenericFibreExtend
