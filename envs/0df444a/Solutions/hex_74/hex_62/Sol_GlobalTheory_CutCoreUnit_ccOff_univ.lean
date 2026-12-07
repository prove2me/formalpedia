-- Prove2me | solution 1 for GlobalTheory.CutCoreUnit.ccOff_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:05:12.503042+00:00
-- url     : https://prove2.me/submissions/54644d4d-c686-483a-9f52-1bd63ecaa73a

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
import Definitions.hex_1b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpansLeContinuousCocyclesStatement
import Definitions.hex_c2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeValueIdealLeDeterminantBoundStatement
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDeltaStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesAboveEllInCutUnitDeltaStatement
import Definitions.hex_5b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocycleBlockLengthLeOfQuadraticRelationStatement
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondFormStatement
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalCongruenceCountOfRootDifferenceUnit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut Module
noncomputable section
open GlobalTheory GlobalTheory.CutCoreUnit
variable {D : D7} (i : D.nd.Loc)
namespace GlobalTheory.CutCoreUnit
theorem _root_.solution (π : D.nd.X i) : ccOff i Set.univ π = ccAt (D.nd.T i) (D.nd.Z i) π := by
  rw [ccOff, ccAt, Ideal.map]
  congr 1
  ext a
  constructor
  · rintro ⟨f, hf, h0, rfl⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    change (⟨f, hf⟩ : D.nd.T i) ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    funext y
    exact h0 y.1 trivial y.2
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.1, f.2, fun x _ hx => ?_, rfl⟩
    change f ∈ RingHom.ker _ at hf
    rw [RingHom.mem_ker] at hf
    exact congrFun hf ⟨x, hx⟩
end GlobalTheory.CutCoreUnit
