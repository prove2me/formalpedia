-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.inK_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:34:56.93734+00:00
-- url     : https://prove2.me/submissions/c781f3c2-ac75-4ebf-b7e5-90672a6fd39b

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ec.hex_09.Thm_GlobalTheory_ZJ_SplitPull_appLE_app
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {S' : Scheme.{0}} {f : S' ⟶ S} {G' : Over S'} [GrpObj G'] {F : G'.left ⟶ G.left} [IsAffineHom F]
    (hF : IsGrpPullback G' G f F) (C : Charts G.left) (a) {Y : Over S'} (k : Y ⟶ G') :
    (C.pull F).InK a k ↔ C.InK a (pushPt hF.1.w k) := by
  have e₁ : (1 : Over.mk (Y.hom ≫ f) ⟶ G).left = (1 : Y ⟶ G').left ≫ F :=
    (congrArg (fun z => z.left) (map_one (pushHom hF Y))).symm
  constructor
  · rintro ⟨h, h₁, e⟩
    have h₂ : ⊤ ≤ (1 : Over.mk (Y.hom ≫ f) ⟶ G).left ⁻¹ᵁ C.W a := by rw [e₁]; exact h₁
    refine ⟨h, h₂, fun j hj => ?_⟩
    exact (appLE_app k.left F _ rfl _ h h _).symm.trans ((e j hj).trans (appLE_app _ F _ e₁ _ h₁ h₂ _))
  · rintro ⟨h, h₂, e⟩
    have h₁ : ⊤ ≤ ((1 : Y ⟶ G').left ≫ F) ⁻¹ᵁ C.W a := by rw [← e₁]; exact h₂
    refine ⟨h, h₁, fun j hj => ?_⟩
    exact (appLE_app k.left F _ rfl _ h h _).trans ((e j hj).trans (appLE_app _ F _ e₁ _ h₁ h₂ _).symm)
end GlobalTheory.ZJ.GenericInv
