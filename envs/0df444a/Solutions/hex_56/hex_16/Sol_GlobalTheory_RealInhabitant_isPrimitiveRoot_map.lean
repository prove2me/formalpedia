-- Prove2me | solution 1 for GlobalTheory.RealInhabitant.isPrimitiveRoot_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:58:17.210408+00:00
-- url     : https://prove2.me/submissions/35c95a07-fd34-4c20-b686-f95ee99a6583

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealInhabitant
open TorsionGenerators NumberField
namespace GlobalTheory.RealInhabitant
theorem _root_.solution {B F : Type} [CommRing B] [IsDomain B] [Field F] (σ : B →+* F) {M : ℕ} (hM : (M : F) ≠ 0)
    {z : Bˣ} (hz : IsPrimitiveRoot z M) : IsPrimitiveRoot (Units.map σ.toMonoidHom z) M := by
  have : NeZero (M : F) := ⟨hM⟩
  have h₀ : 0 < M := Nat.pos_of_ne_zero fun e => hM (by rw [e, Nat.cast_zero])
  have h := ((IsPrimitiveRoot.coe_units_iff.2 hz).isRoot_cyclotomic h₀).map (f := σ)
  rw [Polynomial.map_cyclotomic] at h
  exact IsPrimitiveRoot.coe_units_iff.1 (Polynomial.isRoot_cyclotomic_iff.1 h)
end GlobalTheory.RealInhabitant
