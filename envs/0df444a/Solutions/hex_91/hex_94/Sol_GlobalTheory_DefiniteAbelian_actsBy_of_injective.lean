-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.actsBy_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:51.822755+00:00
-- url     : https://prove2.me/submissions/b66806c3-cb0e-44a5-b445-ee86e7386436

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
import Theorems.hex_07.hex_d6.Thm_GlobalTheory_DefiniteAbelian_ext_of_injective
import Theorems.hex_85.hex_a2.Thm_GlobalTheory_DefiniteAbelian_dual_base
import Theorems.hex_93.hex_42.Thm_GlobalTheory_DefiniteAbelian_fst_dual
import Theorems.hex_08.hex_ae.Thm_GlobalTheory_DefiniteAbelian_scale_dual
import Theorems.hex_f8.hex_ad.Thm_GlobalTheory_Diag_epsScaleR_base
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]
variable {R : Type} [CommRing R]
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {G : Over S} [GrpObj G] [IsSeparated G.hom] {φ : G ⟶ G} (i : R →+* k)
    (hi : Function.Injective i) (x : Sp R ⟶ S) (c : R) (H : ActsBy G φ (spMap i ≫ x) (i c)) :
    ActsBy G φ x c := by
  intro v hv h0
  have := H (spMap (dualMapR i) ≫ v) (by rw [Category.assoc, hv, reassoc_of% dual_base i])
    (by rw [reassoc_of% fst_dual i, h0, Category.assoc])
  refine ext_of_injective (dualMapR i) (fun a b e => ?_) G.hom _ _ ?_ ?_
  · have e₁ := congrArg TrivSqZeroExt.fst e
    have e₂ := congrArg TrivSqZeroExt.snd e
    simp [dualMapR] at e₁ e₂
    exact TrivSqZeroExt.ext (hi e₁) (hi e₂)
  · rw [Category.assoc, Over.w, Category.assoc, hv, ← reassoc_of% Diag.epsScaleR_base c]
  · rw [← Category.assoc, this, reassoc_of% scale_dual i c]
end GlobalTheory.DefiniteAbelian
