-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.actsBy_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:37:34.08589+00:00
-- url     : https://prove2.me/submissions/fbfdc3c1-42bb-430d-92f1-ac28891351ba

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
import Theorems.hex_90.hex_1f.Thm_GlobalTheory_DefiniteAbelian_unit_pull
import Theorems.hex_73.hex_39.Thm_GlobalTheory_DefiniteAbelian_unit_hom
import Theorems.hex_f8.hex_ad.Thm_GlobalTheory_Diag_epsScaleR_base
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {F : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G f F) {φ : G ⟶ G} {φ' : G' ⟶ G'} (hφ : φ'.left ≫ F = F ≫ φ.left)
    (t : Sp k ⟶ S') (c : k) : ActsBy G' φ' t c ↔ ActsBy G φ (t ≫ f) c := by
  constructor
  · intro H v hv h0
    let v' := h.1.lift v (spMap (algebraMap k (DualNumber k)) ≫ t) (by rw [hv, Category.assoc])
    have e₁ : v' ≫ F = v := h.1.lift_fst _ _ _
    have e₂ : v' ≫ G'.hom = _ := h.1.lift_snd _ _ _
    have := H v' e₂ (h.1.hom_ext (by rw [Category.assoc, e₁, h0, Category.assoc, Category.assoc, unit_pull h])
      (by rw [Category.assoc, e₂, Category.assoc, unit_hom, reassoc_of% Diag.fstHom_base (R := k), Category.comp_id]))
    rw [← e₁, Category.assoc, ← hφ, reassoc_of% this]
  · intro H v hv h0
    have := H (v ≫ F) (by rw [Category.assoc, h.1.w, reassoc_of% hv])
      (by rw [reassoc_of% h0, unit_pull h, Category.assoc])
    refine h.1.hom_ext (by rw [Category.assoc, hφ, ← Category.assoc, this, Category.assoc]) ?_
    rw [Category.assoc, Over.w, Category.assoc, hv, ← reassoc_of% Diag.epsScaleR_base c]
end GlobalTheory.DefiniteAbelian
