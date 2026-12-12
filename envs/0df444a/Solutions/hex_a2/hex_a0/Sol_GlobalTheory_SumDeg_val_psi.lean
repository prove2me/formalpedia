-- Prove2me | solution 1 for GlobalTheory.SumDeg.val_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:02:22.327719+00:00
-- url     : https://prove2.me/submissions/fe88012a-5f92-4b53-89c4-7f99ec48ab37

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_SumDeg_val_extAt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
variable [IsIso (lift a₁ a₂)]
variable (h : P.L = sL D₁ D₂ P a₁ a₂)
namespace GlobalTheory.SumDeg
theorem _root_.solution (x : D₁.X × D₂.X) {y : (TK R).left} {J} (hJ : Good (sL D₁ D₂ P a₁ a₂) y J)
    {J₁} (hJ₁ : Good D₁.P.L y J₁) {J₂} (hJ₂ : Good D₂.P.L y J₂) :
    val ((sumPre D₁ D₂ P a₁ a₂ h).psi x) (𝟙 _) y J =
      (chg₂ D₁.P.L D₂.P.L a₁.left a₂.left y J J₁ J₂ (ptK (sC D₁ D₂ P a₁ a₂ x)))⁻¹ *
        (val (D₁.psi x.1) (𝟙 _) y J₁ * val (D₂.psi x.2) (𝟙 _) y J₂) := by
  refine (val_extAt D₁.P.L D₂.P.L a₁.left a₂.left _ (-1) _ (ptK_fst D₁ D₂ P a₁ a₂ x) (D₁.psi x.1)
      _ (ptK_snd D₁ D₂ P a₁ a₂ x) (D₂.psi x.2) (D₁.psi_gen x.1) (D₂.psi_gen x.2) (𝟙 _) hJ hJ₁ hJ₂).trans ?_
  rw [Category.id_comp, zpow_neg_one]
end GlobalTheory.SumDeg
