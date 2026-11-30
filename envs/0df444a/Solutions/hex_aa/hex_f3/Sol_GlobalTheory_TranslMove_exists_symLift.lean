-- Prove2me | solution 1 for GlobalTheory.TranslMove.exists_symLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:33:30.240376+00:00
-- url     : https://prove2.me/submissions/4371d4f2-0464-49d2-bfdb-ef616c1e857b

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_23.hex_68.Thm_GlobalTheory_TranslMove_exists_genRel
import Theorems.hex_a0.hex_20.Thm_GlobalTheory_TranslMove_pt_pow
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_TranslMove_pt_inv
import Theorems.hex_3f.hex_e4.Thm_GlobalTheory_TranslMove_pt_transl
import Theorems.hex_47.hex_44.Thm_GlobalTheory_TranslMove_lift_comm
import Theorems.hex_ab.hex_17.Thm_GlobalTheory_TranslMove_secRel_twist
import Theorems.hex_bd.hex_56.Thm_GlobalTheory_TranslMove_transl_snd
import Theorems.hex_65.hex_da.Thm_GlobalTheory_TranslMove_transl_transl
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_TranslMove_translPt_one
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_TranslMove_neg_snd
import Theorems.hex_93.hex_65.Thm_GlobalTheory_TranslMove_neg_transl
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_TranslMove_telescope
import Theorems.hex_09.hex_e5.Thm_GlobalTheory_TranslMove_sym_cancel
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_4c.hex_10.Thm_GlobalTheory_ThetaPullback_val_powGen
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ThetaPullback_val_symGen
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left} {L₀ : LB G.left} {L₁ : LB A.left}
  (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {w : LB.Iso L₁ (L₀.pull φ)} (hw : w.IsGen)
  {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
  (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
include hp hL₀ hL₁ hw h₁ h₂
namespace GlobalTheory.TranslMove
theorem _root_.solution [IsCommMonObj A] {k : ℤ} {n : ℕ} (hk : ∀ θ : ThetaGrp A L₁ k T, θ.pt ^ n = 1) {x : T ⟶ A}
    {x₀ : T₀ ⟶ G} (hx : τ ≫ x₀.left = x.left ≫ φ) {θ₀ : ThetaGrp G L₀ k T₀} (H : SymLift G L₀ k n x₀ θ₀) :
    ∃ θ : ThetaGrp A L₁ k T, SymLift A L₁ k n x θ ∧ ∀ s₀ t₀ s, IsActOf G L₀ k θ₀ s₀ t₀ → SecRel w Ψ s₀ s →
      ∃ t, IsActOf A L₁ k θ s t ∧ SecRel w Ψ t₀ t := by
  obtain rfl := H.pt_eq
  have tr : ∀ {y : T ⟶ A} {y₀ : T₀ ⟶ G}, τ ≫ y₀.left = y.left ≫ φ →
      (translT A y).left ≫ Ψ = Ψ ≫ (translT G y₀).left := fun hy => lift_comm h₁ (pt_transl hp h₁ h₂ hy) h₂
  have hi : Ψ ≫ (snd T₀ G ≫ (GrpObj.inv : G ⟶ G)).left = (snd T A ≫ (GrpObj.inv : A ⟶ A)).left ≫ φ := pt_inv hp h₂
  have ng : (negT A T).left ≫ Ψ = Ψ ≫ (negT G T₀).left := lift_comm h₁ hi h₂
  obtain ⟨u, hu, hv⟩ := exists_genRel hL₀ hL₁ hw Ψ h₂ (pt_transl hp h₁ h₂ hx) θ₀.φ θ₀.isGen
  have hxn : x ^ n = 1 := hk ⟨x, u, hu⟩
  refine ⟨⟨x, u, hu⟩, ⟨rfl, ?_, ?_⟩, fun s₀ t₀ s ha hs => ?_⟩
  · refine corr_of_val hL₁ fun y J hJ => ?_
    obtain ⟨J₀, hJ₀⟩ := exists_good_pt hL₀ y
    have e := (ThetaPullback.val_powGen θ₀ n Ψ hJ₀).symm.trans ((val_corr hJ₀ H.pow_eq _).trans (val_one _))
    refine (ThetaPullback.val_powGen ⟨x, u, hu⟩ n _ hJ).trans (Eq.trans ?_ (val_one _).symm)
    refine telescope n (fun j => wv w y J₀ J (translPt A (x ^ j)).left ^ k) _ (by rw [hxn, pow_zero]) (Eq.trans ?_ e)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← tr (pt_pow hp hx j), hv _ _ y J₀ J hJ₀ hJ, transl_snd, transl_transl, ← pow_succ', zpow_neg, Category.id_comp]
  · obtain ⟨ν₀, hν₀, hs⟩ := H.sym
    obtain ⟨ν, hν, hn⟩ := exists_genRel hL₀ hL₁ hw Ψ h₂ hi ν₀ hν₀
    refine ⟨ν, hν, corr_of_val hL₁ fun y J hJ => ?_⟩
    obtain ⟨J₀, hJ₀⟩ := exists_good_pt hL₀ y
    have e := (ThetaPullback.val_symGen θ₀ ν₀ Ψ hJ₀).symm.trans ((val_corr hJ₀ hs _).trans (val_one _))
    refine (ThetaPullback.val_symGen ⟨x, u, hu⟩ ν _ hJ).trans (Eq.trans ?_ (val_one _).symm)
    have a₂ := hn _ (𝟙 _) y J₀ J hJ₀ hJ
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at a₂
    rw [← tr (pt_inv hp hx), ← ng, hv _ _ y J₀ J hJ₀ hJ, hv _ _ y J₀ J hJ₀ hJ, hn _ _ y J₀ J hJ₀ hJ, a₂, transl_snd,
      transl_transl, mul_inv_cancel, translPt_one, neg_snd, neg_transl] at e
    simp only [zpow_neg] at e
    rw [Category.id_comp, Category.id_comp]
    exact sym_cancel e
  · obtain ⟨t, ht⟩ := exists_isTwistPull A (ψ := translT A x) (hm := lift_snd _ _) hL₁ hu s
    exact ⟨t, ht, secRel_twist (tr hx) hv ha ht hs⟩
end GlobalTheory.TranslMove
