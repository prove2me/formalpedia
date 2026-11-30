-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceFamilyOverlap.isHT_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:44.719256+00:00
-- url     : https://prove2.me/submissions/fe408d13-5426-440d-8e6a-18de45157562

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_ad.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIso
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Definitions.hex_02.hex_1b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyOverlap
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_34.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_exists_hom
import Theorems.hex_8d.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_exists_pt
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_valAt_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceFamilyOverlap
namespace PositivityTheory.Xgn.SequenceFamilyOverlap
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ₁ Γ₂ : QFGroup R T}
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {N : ℕ} {i₁ : Γ₁.G.left ⟶ G.left}
    {i₂ : Γ₂.G.left ⟶ G.left} (h₁ : Γ₁.IsTorsionAlong G x N i₁) (h₂ : Γ₂.IsTorsionAlong G x N i₂)
    (hp : ∀ t t', (Γ₂.pt t).left ≫ i₂ = (Γ₁.pt t').left ≫ i₁ → t' = t)
    {L : Type} [AddCommGroup L] [Module R L] {M : LieModel G x L} {χ : T →* Rˣ} {w : Module.Dual R L}
    (H : Γ₁.IsHT i₁ M N χ w) : Γ₂.IsHT i₂ M N χ w := by
  obtain ⟨ψ, hψ⟩ := TorIso.exists_hom h₁ h₂
  obtain ⟨ψ', hψ'⟩ := TorIso.exists_hom h₂ h₁
  have c₁ : ψ ≫ ψ' = 𝟙 _ := h₁.inj _ _ _ (by simp [hψ, hψ'])
  have hf' : ∀ t, (Γ₂.pt t).left ≫ ψ'.left = (Γ₁.pt t).left := fun t => by
    obtain ⟨t', ht'⟩ := TorIso.exists_pt (Γ₁ := Γ₂) (Γ₂ := Γ₁) ψ' t
    have e₁ : (Γ₂.pt t).left ≫ ψ'.left = (Γ₁.pt t').left := congrArg (fun z => z.left) ht'
    have := hp t t' (by rw [← e₁, Category.assoc, hψ'])
    rw [e₁, this]
  obtain ⟨s, hs, hv⟩ := H
  refine ⟨ψ'.left.appTop s, fun t => ?_, fun e => ?_⟩
  · refine (TorIso.valAt_comp _ _ s).symm.trans ?_
    rw [hf']
    exact hs t
  · obtain ⟨v, v₁, v₂, v₃⟩ := hv e
    have e₁ : ψ.left ≫ ψ'.left = 𝟙 _ := congrArg (fun z => z.left) c₁
    refine ⟨v ≫ ψ.left, ?_, ?_, ?_⟩
    · rw [Category.assoc, Over.w ψ, v₁]
    · rw [Category.assoc, hψ, v₂]
    · refine (TorIso.valAt_comp _ _ s).symm.trans ?_
      rw [Category.assoc, e₁, Category.comp_id]
      exact v₃
end PositivityTheory.Xgn.SequenceFamilyOverlap
