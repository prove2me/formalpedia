-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.model_identification_of_explicit_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:28.876394+00:00
-- url     : https://prove2.me/submissions/9d54b8c2-d673-4119-9a32-4d4c1e0494f4

import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
import Definitions.hex_b2.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoLatLeTwoSp
import Definitions.hex_6e.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_07.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_covY
import Theorems.hex_e4.hex_ab.Thm_Formalism_MainNotions_flipOneThree_Pf_twoLat_le_twoSp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (h : TiePsi) : TwoLetterModelIdentification := by
  intro p n' R m hm
  obtain ⟨hinj, hsp, hdw, hker, hlat⟩ := h p n' R m hm
  let e : ∀ P Q : ℕ, PolAB R.Kf (m + 1) P Q →ₗ[R.Kf] twoSp R.Kf m P Q := fun P Q =>
    ((PsiXY R.Kf m).toLinearMap.domRestrict (PolAB R.Kf (m + 1) P Q)).codRestrict (twoSp R.Kf m P Q)
      (fun f => (hsp P Q _).2 ⟨f.1, f.2, rfl⟩)
  have he : ∀ P Q, Function.Bijective (e P Q) := fun P Q => by
    refine ⟨fun f g hfg => Subtype.ext (hinj (congrArg Subtype.val hfg)), fun x => ?_⟩
    obtain ⟨f, hf, hfx⟩ := (hsp P Q x.1).1 x.2
    exact ⟨⟨f, hf⟩, Subtype.ext hfx⟩
  let α : ∀ P Q : ℕ, twoSp R.Kf m P Q ≃ₗ[R.Kf] PolAB R.Kf (m + 1) P Q := fun P Q =>
    (LinearEquiv.ofBijective (e P Q) (he P Q)).symm
  have hαe : ∀ P Q (x : twoSp R.Kf m P Q),
      PsiXY R.Kf m (α P Q x : PolXY R.Kf (m + 1)) = x := fun P Q x => by
    have h1 := (LinearEquiv.ofBijective (e P Q) (he P Q)).apply_symm_apply x
    exact congrArg Subtype.val h1
  let β : ∀ a b : ℕ, PolAB R.Kf (m + 1) a b →ₗ[R.Kf] dualWeyl R.Kf (m + 1) (m + 1) (nuOf (wtPQ m a b)) :=
    fun a b => (((deltaB R.Kf m).comp (PsiXY R.Kf m)).toLinearMap.domRestrict
      (PolAB R.Kf (m + 1) a b)).codRestrict _ (fun f => (hdw a b _).2 ⟨f.1, f.2, rfl⟩)
  have hβ : ∀ a b (f : PolAB R.Kf (m + 1) a b),
      (β a b f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R.Kf) = deltaB R.Kf m (PsiXY R.Kf m f) :=
    fun a b f => rfl
  have ha : ∀ i, deltaB R.Kf m (PsiXY R.Kf m (X (Sum.inl i))) = X (i, (0 : Fin (m + 1))) := by
    intro i
    simp only [PsiXY, aeval_X, Sum.elim_inl, deltaB, rename_X]
  have hc : ∀ i, deltaB R.Kf m (PsiXY R.Kf m (X (Sum.inr i))) = covY R.Kf m i := by
    intro i
    simp only [PsiXY, aeval_X, Sum.elim_inr, deltaB, rename_rename]
    rw [show (Prod.snd ∘ Prod.mk false : Fin (m + 1) × Fin (m + 1) → Fin (m + 1) × Fin (m + 1)) = id from rfl,
      rename_id, AlgHom.id_apply]
  have hh0 : deltaB R.Kf m (PsiXY R.Kf m (hXY R.Kf (m + 1))) = 0 := by
    simp only [hXY, map_sum, map_mul, ha, hc]
    exact sum_covY R.Kf m (by omega)
  refine ⟨α, β, ?_, ?_, ?_⟩
  · intro a b y
    obtain ⟨f, hf, hfy⟩ := (hdw a b y.1).1 y.2
    exact ⟨⟨f, hf⟩, Subtype.ext hfy⟩
  · intro a b f
    constructor
    · intro h0
      have h1 : deltaB R.Kf m (PsiXY R.Kf m f) = 0 := by
        rw [← hβ]
        exact congrArg Subtype.val h0
      exact hker a b f.1 f.2 h1
    · rintro ⟨G, _, hfG⟩
      apply Subtype.ext
      rw [hβ, hfG, map_mul, map_mul, hh0, zero_mul]
      rfl
  · intro Λ hΛ
    obtain ⟨g', h1, h2⟩ := hlat Λ hΛ
    refine ⟨g', fun P Q x => ?_, fun a b y => ?_⟩
    · constructor
      · intro hx
        have hxs := twoLat_le_twoSp m P Q Λ hΛ x hx
        refine ⟨hxs, ?_⟩
        rw [← h1 P Q _ (α P Q ⟨x, hxs⟩).2, hαe]
        exact hx
      · rintro ⟨hxs, hl⟩
        have h3 := (h1 P Q _ (α P Q ⟨x, hxs⟩).2).2 hl
        rwa [hαe] at h3
    · rw [h2 a b y]
      constructor
      · rintro ⟨f, hf, hl, hfy⟩
        exact ⟨⟨f, hf⟩, hl, hfy⟩
      · rintro ⟨f, hl, hfy⟩
        exact ⟨f.1, f.2, hl, hfy⟩
end Formalism.MainNotions.flipOneThree.Pf
