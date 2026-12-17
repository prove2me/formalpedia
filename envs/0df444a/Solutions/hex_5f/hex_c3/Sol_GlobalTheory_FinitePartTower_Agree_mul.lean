-- Prove2me | solution 1 for GlobalTheory.FinitePartTower.Agree.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:18.801262+00:00
-- url     : https://prove2.me/submissions/8079f6e6-ece9-4597-b166-b8b29c2ea266

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_27.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselian
import Theorems.hex_a7.hex_21.Thm_GlobalTheory_FinitePartTower_Agree_symm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt GlobalTheory.AdicColimit IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out (thick thickObj thickMap jK)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FinitePartTower
variable {R : Type} [CommRing R] {I : Ideal R} {G Gt : Over (Sp R)} {H : ∀ e : ℕ, Over (Sp (R ⧸ I ^ (e + 1)))}
  (F : ∀ e, (H e).left ⟶ G.left) (Ft : ∀ e, (H e).left ⟶ Gt.left)
variable {F Ft}
variable [GrpObj G] [GrpObj Gt] [∀ e, GrpObj (H e)]
namespace GlobalTheory.FinitePartTower
namespace Agree
theorem _root_.solution (hF : ∀ e, IsGrpPullback (H e) G (thick R I e) (F e))
    (hFt : ∀ e, IsGrpPullback (H e) Gt (thick R I e) (Ft e)) {T : Over (Sp R)} {x x' : T ⟶ G} {y y' : T ⟶ Gt}
    (h : Agree F Ft x y) (h' : Agree F Ft x' y') : Agree F Ft (x * x') (y * y') := fun e Y k s w => by
  obtain ⟨a, h₁, h₂⟩ := h e Y k s w
  obtain ⟨a', h₁', h₂'⟩ := h' e Y k s w
  have o : ∀ {b : Y ⟶ (H e).left} {z : T ⟶ G}, b ≫ F e = k ≫ z.left → b ≫ (H e).hom = s := fun {b z} hb => by
    rw [← cancel_mono (thick R I e), Category.assoc, ← (hF e).1.w, ← Category.assoc, hb, Category.assoc, Over.w, w]
  let b : Over.mk s ⟶ H e := Over.homMk a (o h₁)
  let b' : Over.mk s ⟶ H e := Over.homMk a' (o h₁')
  let k' : Over.mk ((Over.mk s).hom ≫ thick R I e) ⟶ T := Over.homMk k w
  refine ⟨(b * b').left, ?_, ?_⟩
  · rw [← (hF e).2 _ b b' (k' ≫ x) (k' ≫ x') h₁.symm h₁'.symm, ← MonObj.comp_mul]; rfl
  · rw [← (hFt e).2 _ b b' (k' ≫ y) (k' ≫ y') h₂.symm h₂'.symm, ← MonObj.comp_mul]; rfl
end Agree
end GlobalTheory.FinitePartTower
