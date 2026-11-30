-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.eq_unit_mul_zpow_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:45.71257+00:00
-- url     : https://prove2.me/submissions/ac9c65ea-a1e5-4ce4-9222-c5e39d863b3f

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_37.hex_30.Thm_GlobalTheory_GaloisDescent_mem_range_algebraMap_of_forall_algEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.UnramTorsion
theorem _root_.solution {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (T : Subring F)
    [IsDiscreteValuationRing T] {ϖ : T} (hϖ : Irreducible ϖ) (x : F) (hx : x ≠ 0)
    (h : ∀ σ : F ≃+* F, (∀ t ∈ T, σ t = t) → σ x = x) : ∃ (v : ℤ) (u : Tˣ), x = ((u : T) : F) * (ϖ : F) ^ v := by
  letI : Algebra (FractionRing T) F := FractionRing.liftAlgebra T F
  have : IsScalarTower T (FractionRing T) F := FractionRing.isScalarTower_liftAlgebra T F
  have : CharZero (FractionRing T) := (algebraMap (FractionRing T) F).charZero
  obtain ⟨y, rfl⟩ := GlobalTheory.GaloisDescent.mem_range_algebraMap_of_forall_algEquiv (K := FractionRing T) x fun σ =>
    h σ.toRingEquiv fun t ht => by
      have := σ.commutes (algebraMap T (FractionRing T) ⟨t, ht⟩)
      rwa [← IsScalarTower.algebraMap_apply] at this
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ
    (x := y) (fun e => hx (by rw [e, map_zero]))
  refine ⟨v, u, ?_⟩
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  rfl
end GlobalTheory.UnramTorsion
