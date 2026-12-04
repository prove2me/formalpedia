-- Prove2me | solution 1 for GlobalTheory.ExpansionValueZero.value_sub_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:11:43.151705+00:00
-- url     : https://prove2.me/submissions/4d8c52e6-2d43-4d6e-9292-c992d79d075e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_ExpansionValueZero_cst_sum
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_ExpansionValueZero_eSec_fstG
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_ExpansionValueZero_eSec_pG
import Theorems.hex_c4.hex_6b.Thm_GlobalTheory_ExpansionValueZero_wv_rig
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.ExpansionValueZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.ExpansionValueZero
theorem _root_.solution (e k : ℕ) (σ : H0 U.LG.L k) (g : ∀ α : D.toPre.X, D.toPre.SecB k α)
    (hE : U.ExpandsAt e k σ g) (x : R)
    (hx : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good U.LG.L z J →
      sval σ (r ≫ eSec G) z J = cst r z x * (val (L := U.LG.L) U.LG.rig r z J ^ k).val)
    (a : D.toPre.X → R)
    (ha : ∀ α (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good D.toPre.P.L z J →
      sval (g α) (r ≫ eSec D.toPre.P.A) z J = cst r z (a α) * (val (L := D.toPre.P.L) D.toPre.rig r z J ^ k).val) :
    ∃ S : Finset D.toPre.X, ∀ T : Finset D.toPre.X, S ⊆ T → x - ∑ α ∈ T, a α ∈ I ^ (e + 1) := by
  obtain ⟨S, hS⟩ := expandsAt_val U e k σ g hE
  have hp : unitE I G e ≫ pGl U e = thick R I e ≫ eSec D.toPre.P.A := eSec_pG I (U.gt e)
  have hf : unitE I G e ≫ fGl I G e = thick R I e ≫ eSec G := eSec_fstG I e G
  have hc : ∀ (z : Sp (R ⧸ I ^ (e + 1))) (c : R),
      cst (thick R I e) z c = cst (𝟙 _) z (Ideal.Quotient.mk (I ^ (e + 1)) c) := fun z c => H1.gs_spec _ z c
  refine ⟨S, fun T hT => ?_⟩
  rw [← Ideal.Quotient.eq]
  refine H1.cst_ext fun z => ?_
  rw [← hc, ← hc, cst_sum]
  choose J hJ using fun ψ : Sp (R ⧸ I ^ (e + 1)) ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (ψ z)
  choose J' hJ' using fun ψ : Sp (R ⧸ I ^ (e + 1)) ⟶ G.left => exists_chart U.LG.isLB (ψ z)
  have hJ : Good D.toPre.P.L z J := hJ
  have hJ' : Good U.LG.L z J' := hJ'
  obtain ⟨h₀, h₁⟩ := hS _ (unitE I G e) z J hJ
  have h₂ := h₁ (J' (thick R I e ≫ eSec G))
    ((congrArg (fun q => q z ∈ U.LG.L.U (J' (thick R I e ≫ eSec G))) hf).mpr (hJ' _))
  have hs : sv U k σ (unitE I G e ≫ fGl I G e) z (J' (thick R I e ≫ eSec G)) =
      cst (thick R I e) z x * (val (L := U.LG.L) U.LG.rig (thick R I e) z J' ^ k).val := by
    rw [hf]
    exact (sval_of σ _ z J' (fun _ => J' (thick R I e ≫ eSec G)) (fun _ => by rw [Category.comp_id])).symm.trans
      (hx _ _ z J' hJ')
  have ht : ∀ α, val (tG U e α) (unitE I G e) z J = 1 := fun α => by
    have := (val_pull hJ (tG U e α) (unitE I G e) (𝟙 _)).symm.trans
      ((val_corr hJ ((U.gt e).t_unit α) _).trans (val_one _))
    rwa [Category.id_comp] at this
  have hg : ∀ α, sval (g α) (unitE I G e ≫ pGl U e) z J =
      cst (thick R I e) z (a α) * (val (L := D.toPre.P.L) D.toPre.rig (thick R I e) z J ^ k).val := fun α => by
    rw [hp]; exact ha α _ _ z J hJ
  have hw := wv_rig U e z hJ hJ'
  refine (val (L := D.toPre.P.L) D.toPre.rig (thick R I e) z J ^ k).mul_left_inj.1 ?_
  rw [Finset.sum_mul, ← Finset.sum_subset hT (fun α _ hα => (hg α).symm.trans (h₀ α hα))]
  rw [hs, mul_left_comm, ← Units.val_mul, ← mul_pow] at h₂
  refine Eq.trans (by rw [← hw]) (h₂.trans (Finset.sum_congr rfl fun α _ => ?_))
  rw [ht, hg, Units.val_one, _root_.mul_one]
end GlobalTheory.ExpansionValueZero
