-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.exists_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:17:02.45219+00:00
-- url     : https://prove2.me/submissions/430f2ea1-4c65-44b9-a60b-a7aad1a31f0c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution {A₀ A F : Type} [CommRing A₀] [IsDomain A₀] [CommRing A] [IsDomain A] [Field F] [IsAlgClosed F]
    (α : A₀ →+* A) (hα : Function.Injective α) (hf : α.Finite) (ω : A₀ →+* F) (hω : Function.Injective ω) :
    ∃ ψ : A →+* F, Function.Injective ψ ∧ ∀ r, ψ (α r) = ω r := by
  letI := α.toAlgebra
  letI := ω.toAlgebra
  have : Module.Finite A₀ A := hf
  have : FaithfulSMul A₀ A := (faithfulSMul_iff_algebraMap_injective _ _).2 hα
  have : FaithfulSMul A₀ F := (faithfulSMul_iff_algebraMap_injective _ _).2 hω
  let ψ : A →ₐ[A₀] F := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, ?_, fun r => ψ.commutes r⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_comap_eq_bot (R := A₀) ?_
  rw [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
  intro x y h
  exact hω ((ψ.commutes x).symm.trans (h.trans (ψ.commutes y)))
end GlobalTheory.ArcPointDescent
