-- Prove2me | solution 1 for GlobalTheory.Mum.Conj.FamBij.famMapTw_comp_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:25.752317+00:00
-- url     : https://prove2.me/submissions/3458bf96-ce29-471a-8dc5-7eeb909315d7

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
import Theorems.hex_19.hex_05.Thm_GlobalTheory_Mum_Conj_FamBij_twF_comp_eq_id
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj GlobalTheory.Mum.Conj.FamBij
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.Mum.Conj.FamBij
theorem _root_.solution (D : DegPre R) {σ τ : Kb R →ₐ[FractionRing R] Kb R} (h : ∀ x, τ (σ x) = x) :
    famMapTw D τ ≫ famMapTw D σ = 𝟙 _ := by
  have : lift (fst (TF (R := R) (Kb R)) D.P.A ≫ twF τ) (snd (TF (R := R) (Kb R)) D.P.A) ≫
      lift (fst (TF (R := R) (Kb R)) D.P.A ≫ twF σ) (snd (TF (R := R) (Kb R)) D.P.A) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst_assoc, Category.assoc, twF_comp_eq_id h, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  exact this
end GlobalTheory.Mum.Conj.FamBij
