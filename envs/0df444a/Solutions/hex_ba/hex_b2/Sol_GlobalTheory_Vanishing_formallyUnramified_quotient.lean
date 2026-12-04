-- Prove2me | solution 1 for GlobalTheory.Vanishing.formallyUnramified_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:07:37.329488+00:00
-- url     : https://prove2.me/submissions/eae82566-5d14-4807-a3b1-ac3de4497e79

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable (I : Y.IdealSheafData)
variable {L : LB Y} (hL : L.IsLB) {ι : Type} (s : ι → L.Sec)
variable {p : Y ⟶ Sp k}
namespace GlobalTheory.Vanishing
theorem _root_.solution (h : FormallyUnramified (I.subschemeι ≫ p)) (W : Y.affineOpens) :
    ((Ideal.Quotient.mk (I.ideal W)).comp (algX p W.1)).FormallyUnramified := by
  have h₁ := HasRingHomProperty.appLE @FormallyUnramified (I.subschemeι ≫ p) h
    ⟨⊤, isAffineOpen_top _⟩ ⟨_, W.2.preimage I.subschemeι⟩ le_top
  have h₂ := RingHom.FormallyUnramified.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv h₁
  let e : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ W.1) ≃+* Γ(Y, W.1) ⧸ I.ideal W :=
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι_app_surjective W)).symm.trans
      (Ideal.quotEquivOfEq (I.ker_subschemeι_app W))
  have h₃ := RingHom.FormallyUnramified.respectsIso.1 _ e h₂
  have e₁ := Scheme.Hom.appLE_comp_appLE I.subschemeι p ⊤ W.1 (I.subschemeι ⁻¹ᵁ W.1) le_top le_rfl
  have e₂ (a : Γ(Y, W.1)) : e ((I.subschemeι.app W.1).hom a) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.trans_apply, ← RingHom.quotientKerEquivOfSurjective_apply_mk
      (I.subschemeι_app_surjective W), RingEquiv.symm_apply_apply]
    rfl
  rw [Scheme.Hom.appLE_eq_app] at e₁
  refine (congrArg RingHom.FormallyUnramified (RingHom.ext fun c => ?_)).mp h₃
  exact (congrArg e (congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
    e₁).symm).trans (e₂ _)
end GlobalTheory.Vanishing
