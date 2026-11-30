-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.isProper_of_actsBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:13.438527+00:00
-- url     : https://prove2.me/submissions/15e8e70d-3d99-41eb-966b-999861e86a83

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_91.hex_2c.Thm_GlobalTheory_DefiniteAbelian_subsingleton_of_scalar
import Theorems.hex_4c.hex_d2.Thm_GlobalTheory_DefiniteAbelian_act_natCast
import Theorems.hex_ca.hex_87.Thm_GlobalTheory_DefiniteAbelian_diagMap_nsmul
import Theorems.hex_7b.hex_26.Thm_GlobalTheory_Diag_diagMap_chi
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_Diag_diagMap_injective
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_Diag_lieVec_comp_diagMap
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_Diag_lieVec_injective
import Theorems.hex_71.hex_8e.Thm_GlobalTheory_Diag_lieVec_smul_left
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_e9.hex_a3.Thm_GlobalTheory_SemiRigid_exists_eq_mul
import Theorems.hex_c9.hex_21.Thm_GlobalTheory_SemiRigid_exists_torus_and_quotient_hom
import Theorems.hex_53.hex_30.Thm_GlobalTheory_SplitTorusHom_exists_addMonoidHom
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_TorusUnit_charUnit_val
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b1.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_coord_comp
import Theorems.hex_55.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_charUnit_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O]
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {k : Type} [Field k] {G : Over (Sp k)} [GrpObj G] (T : TorusExtension G) (a : OAct O G)
    {w : O} {m d : ℕ} (hd : d.Prime) (hm : 4 * m = 1 + d) (hw : w * w + m = w) (c : k)
    (H : ActsBy G (a.act w) (𝟙 _) c) : IsProper G.hom := by
  letI := T.addCommGroup; letI := T.grpB
  have := T.free
  have := T.finite
  have := T.i_hom
  have := T.q_hom
  have := T.q_flat
  have := T.q_surjective
  have := T.q_quasiCompact
  have := T.isAbelian.proper
  have := a.hom w
  have : Mono T.i := T.isKernel.flip.mono_snd_of_mono
  obtain ⟨α, ⟨_, hα⟩, -⟩ := (SemiRigid.exists_torus_and_quotient_hom T T (a.act w)).1
  obtain ⟨u, hu⟩ := SplitTorusHom.exists_addMonoidHom α
  obtain rfl : α = Diag.diagMap _ u := Diag.hom_ext fun x => by
    have e := hu x
    rw [SplitTorus.charUnit_val, SplitTorus.charUnit_val, ← Diag.diagMap_chi] at e
    rw [← Category.comp_id α, Rosenlicht.coord_comp, ← Category.comp_id (Diag.diagMap _ u), Rosenlicht.coord_comp]
    exact e
  have hrel : u.comp u + m • AddMonoidHom.id T.X = u := by
    apply Diag.diagMap_injective (Sp k)
    have e := congrArg (fun z => T.i ≫ a.act z) hw
    simp only [a.add, a.mul, act_natCast] at e
    rw [← cancel_mono T.i, hα, ← e, Diag.diagMap_add, Diag.diagMap_comp, diagMap_nsmul, MonObj.mul_comp,
      MonObj.comp_mul, Category.assoc, hα, reassoc_of% hα, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp,
      Category.comp_id]
  have hs : Subsingleton T.X := subsingleton_of_scalar u hd hm (fun x => DFunLike.congr_fun hrel x) c fun f x => by
    have e := H (Diag.lieVec f ≫ T.i).left ((Over.w _).trans (Category.comp_id _).symm) (by
      rw [Over.comp_left, reassoc_of% Diag.isTangent_lieVec f, ← Over.comp_left, IsMonHom.one_hom, Category.id_comp])
    have e' : Diag.lieVec (f.comp u) = Diag.lieVec (c • f) := by
      rw [← cancel_mono T.i, ← Diag.lieVec_comp_diagMap, Category.assoc, hα]
      refine Over.OverMorphism.ext ?_
      rw [← Category.assoc, Over.comp_left, e, Over.comp_left, Over.comp_left, Diag.lieVec_smul_left, Category.assoc]
    exact DFunLike.congr_fun (Diag.lieVec_injective e') x
  have hone : T.i = 1 := by
    have e : AddMonoidHom.id T.X = 0 := Subsingleton.elim _ _
    rw [← Category.id_comp T.i, ← Diag.diagMap_id, e, Diag.diagMap_zero, MonObj.one_comp]
  have : Mono T.q := ⟨fun {Z} x y h => by
    obtain ⟨τ, rfl⟩ := SemiRigid.exists_eq_mul T.isKernel h
    rw [hone, MonObj.comp_one, _root_.one_mul]⟩
  have : Mono T.q.left := inferInstanceAs (Mono ((Over.forget _).map T.q))
  have : IsIso T.q.left := Flat.isIso_of_surjective_of_mono _
  rw [← Over.w T.q]
  infer_instance
end GlobalTheory.DefiniteAbelian
