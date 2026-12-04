-- Prove2me | solution 1 for GlobalTheory.VolPoly.exists_vol_linComb_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:10:55.055479+00:00
-- url     : https://prove2.me/submissions/bfbb271a-0b14-4876-b20e-2d7530f7ea50

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVarietyStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolumeStatement
import Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProductsStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousPolynomialVolumePullbackCombina
import Theorems.hex_16.hex_c5.Thm_GlobalTheory_VolPoly_exists_poly
import Theorems.hex_11.hex_88.Thm_GlobalTheory_VolPoly_lbIso_pow
import Theorems.hex_87.hex_b9.Thm_GlobalTheory_VolPoly_lbIso_div
import Theorems.hex_ae.hex_ba.Thm_GlobalTheory_VolPoly_lbIso_div_pow
import Theorems.hex_31.hex_d6.Thm_GlobalTheory_VolPoly_vAmp_of_veryAmpleBy
import Theorems.hex_eb.hex_da.Thm_GlobalTheory_PrimVan_nontrivial_sec_of_lbIso
import Theorems.hex_9c.hex_26.Thm_GlobalTheory_T_eventually_section_and_relAmple_pow_div
import Theorems.hex_a5.hex_eb.Thm_GlobalTheory_T_exists_homogeneous_volume_veryAmple_products
import Theorems.hex_9d.hex_95.Thm_GlobalTheory_T_polarizedAbelian_ample_exists_positive_volume
import Theorems.hex_c3.hex_1f.Thm_GlobalTheory_T_sectionsGrowth_basic_properties_abelianVariety
import Theorems.hex_77.hex_3c.Thm_GlobalTheory_TrivLocus_nontrivial_sec_iff
import Theorems.hex_92.hex_af.Thm_GlobalTheory_VolEx_vAmp_of_veryAmpleBy
import Theorems.hex_97.hex_27.Thm_GlobalTheory_ZV_VAmp_exists_veryAmpleBy
import Theorems.hex_33.hex_1c.Thm_GlobalTheory_exists_veryAmpleBy_of_lbIso
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_isAmpleLB_congr
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolPoly
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV GlobalTheory.CechPic
variable {X : Scheme.{0}} {L : LB X} {I : Type} [Fintype I]
namespace GlobalTheory.VolPoly
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (I : Type) [Fintype I] (φ : I → (P.A.left ⟶ P.A.left)), ∃ Φ : MvPolynomial I ℚ, Φ.IsHomogeneous P.g ∧ ∀ ε : I → ℤ, Out.RelAmple P.A (LB.LinComb P.L φ ε) → Vol P.A.hom (LB.LinComb P.L φ ε) P.g ((MvPolynomial.eval (fun i => (ε i : ℚ)) Φ : ℚ) : ℝ) := by
  intro h₁ h₂ K _ _ P I _ φ
  have := P.isAb.proper
  have h := LB.isLB_linComb P.isLB φ
  have vb := fun x => GlobalTheory.T.sectionsGrowth_basic_properties_abelianVariety K P (LB.LinComb P.L φ x) P.g (h x)
  refine exists_poly (V := fun x δ => Vol P.A.hom (LB.LinComb P.L φ x) P.g δ)
    (Am := fun x => Out.RelAmple P.A (LB.LinComb P.L φ x))
    (VA := fun x => ∃ (m : ℕ) (th : Fin (m + 1) → (LB.LinComb P.L φ x).Sec), VAmp P.A.hom _ th)
    (Eff := fun x => Nontrivial (LB.LinComb P.L φ x).Sec)
    (fun x y hx => ?_) (fun x hx => ?_) (fun x => (vb x).2.1) (fun x x' δ δ' he => ?_) (fun x δ a ha hδ => ?_)
    (fun x hx => (GlobalTheory.T.polarizedAbelian_ample_exists_positive_volume h₁ h₂ K P _ (h x) hx).imp fun _ h => h.2) (fun κ _ w hw => ?_)
  · filter_upwards [GlobalTheory.T.eventually_section_and_relAmple_pow_div K P _ _ (h x) (h y) hx] with t ht
    have hl : (LB.div (lbPow (LB.LinComb P.L φ x) t) (LB.LinComb P.L φ y)).IsLB :=
      LB.isLB_div (LB.isLB_linComb (h x) _ _) (h y)
    have iso := lbIso_div_pow P.isLB φ x y t
    exact ⟨PrimVan.nontrivial_sec_of_lbIso hl (h _) iso ((TrivLocus.nontrivial_sec_iff _).2 ht.1),
      (relAmple_iff_isAmpleLB_of_isAffine P.A (h _)).2 ((isAmpleLB_congr hl (h _) iso).1
        ((relAmple_iff_isAmpleLB_of_isAffine P.A hl).1 ht.2))⟩
  · obtain ⟨d, hd, m, s, hs⟩ := ((relAmple_iff_isAmpleLB_of_isAffine P.A (h _)).1 hx).exists_veryAmpleBy P.A.hom
    obtain ⟨t, ht⟩ := exists_veryAmpleBy_of_lbIso (LB.isLB_linComb (h x) _ _) (h _) (lbIso_pow P.isLB φ x d) hs
    exact ⟨d, hd, m, t, vAmp_of_veryAmpleBy ht⟩
  · obtain ⟨s, hs⟩ := (TrivLocus.nontrivial_sec_iff _).1 (PrimVan.nontrivial_sec_of_lbIso (h _)
      (LB.isLB_div (h x') (h x)) (lbIso_div P.isLB φ x' x).symm he)
    exact ((vb x).2.2.2.2.2 _ s (h x') hs).2 δ δ'
  · exact (GlobalTheory.T.sectionsGrowth_basic_properties_abelianVariety K P _ P.g (LB.isLB_linComb (h x) _ _)).2.2.1 _ _ (h _) (lbIso_pow P.isLB φ x a)
      ((vb x).2.2.2.1 a δ ha hδ)
  · let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨Φ, hΦ, hV⟩ := GlobalTheory.T.exists_homogeneous_volume_veryAmple_products h₁ h₂ K P I φ _ (fun k => w (e k)) Fintype.card_pos fun k => hw (e k)
    refine ⟨MvPolynomial.rename e Φ, hΦ.rename_isHomogeneous, fun n hn => ?_⟩
    have := hV (fun k => n (e k)) fun k => hn (e k)
    have e₁ : ∑ k, (n k : ℤ) • w k = fun i => ∑ k, (n (e k) : ℤ) * w (e k) i := by
      funext i
      rw [Finset.sum_apply]
      exact (e.sum_comp fun k => (n k : ℤ) * w k i).symm
    rw [e₁, MvPolynomial.eval_rename]
    exact this
end GlobalTheory.VolPoly
