-- Prove2me | solution 1 for GlobalTheory.UnramCharVals.tor_charVal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:55:43.472486+00:00
-- url     : https://prove2.me/submissions/8711a368-9b52-40c1-b173-033041b8645e

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Definitions.hex_67.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointFixedOfChartValuesFixedStatement
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointCharacterValuesFixedLocalStatement
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueIsUnitOfPsiUnitOnLocalRingStatement
import Definitions.hex_63.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointCharacterValuePowIsUnitStatement
import Definitions.hex_a0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKTorsionAbelianPartAlgClosedStatement
import Definitions.hex_61.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointsFiniteRepresentativesStatement
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedDvrAdjoiningUnitRootsStatement
import Definitions.hex_0e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairsFixedOverUnramifiedExtension
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_72.hex_54.Thm_GlobalTheory_TorusExt_add_val
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_TorusExt_zero_val
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.UnramCharVals
attribute [local instance] GlobalTheory.TorusExt.gtGroup
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.UnramCharVals
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F] (t : GtPtF D F) (k : ℕ), t.b = 1 → (letI := GlobalTheory.TorusExt.gtGroup D F; k • t = 0) → ∀ (J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L (Z := (TF (R := R) F).left) (closedPoint F) J → ∀ χ, (GlobalTheory.BXOf.sig F (GlobalTheory.TorusExt.charVal t χ (closedPoint F) J) : F) ^ k = 1 := by
  intro R _ _ D F _ _ t k h1 hk J hJ χ
  letI := GlobalTheory.TorusExt.gtGroup D F
  have C : IsCub (th D (T := TF (R := R) F) (closedPoint F) J) := isCub_cubV D.cub hJ
  have key : ∀ i : ℕ, GlobalTheory.TorusExt.charVal (i • t) χ (closedPoint F) J = GlobalTheory.TorusExt.charVal t χ (closedPoint F) J ^ i := by
    intro i
    induction i with
    | zero => rw [zero_nsmul, GlobalTheory.TorusExt.zero_val χ hJ, pow_zero]
    | succ i ih =>
      have e := GlobalTheory.TorusExt.add_val (i • t) t χ hJ
      rw [h1, C.face₃, _root_.mul_one, ih] at e
      rw [succ_nsmul, e, pow_succ]
  have e := key k
  rw [hk, GlobalTheory.TorusExt.zero_val χ hJ] at e
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← e, map_one, Units.val_one]
end GlobalTheory.UnramCharVals
