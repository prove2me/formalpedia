-- Prove2me | solution 1 for GlobalTheory.GtDict.SecFn.fn_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:04.981126+00:00
-- url     : https://prove2.me/submissions/09cdaa1b-0434-4742-be56-bd340fcea08f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Theorems.hex_c0.hex_fa.Thm_GlobalTheory_GtDict_IsFamFn_unique
import Theorems.hex_b6.hex_80.Thm_P2M_GlobalTheory_valAt__add_b0728a15060b
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtDict
variable {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
variable {d}
namespace GlobalTheory.GtDict
namespace SecFn
theorem _root_.solution (σ : d.SecFn) {j : ℕ} [NeZero j] {α : d.A.X} {s s' s'' : D₀.SecB j (d.eX α)}
    (h : ∀ i, s''.f i = s.f i + s'.f i) : σ.fn j α s'' = σ.fn j α s + σ.fn j α s' :=
  Subtype.ext (IsFamFn.unique d (σ.fn_val j α s'') fun z i hi => by
    refine (congrArg _ (h i)).trans ((valAt'_add _ _ _ _).trans ?_)
    rw [σ.fn_val j α s z i hi, σ.fn_val j α s' z i hi, ← add_mul]; rfl)
end SecFn
end GlobalTheory.GtDict
