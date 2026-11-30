-- Prove2me | solution 1 for GlobalTheory.LieTwo.exists_away_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:33:16.532271+00:00
-- url     : https://prove2.me/submissions/a6c5b470-1586-4f3a-aacf-2e93974bdc80

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_8b.hex_f2.Thm_GlobalTheory_LieTwo_isLieBasisOver_of_expBij
import Theorems.hex_98.hex_7d.Thm_GlobalTheory_LieTwo_expBij_of_isUnit
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_24.hex_e1.Thm_GlobalTheory_SqZero_expBij_of_span
import Theorems.hex_f8.hex_9a.Thm_GlobalTheory_SqZero_isAway_awayHom
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_c4.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_one
import Theorems.hex_0c.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_pullR
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieTwo
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_comp spMap_id comp_one' isTan_iff isLieComb_iff fB pushR pullR
  pushR_inj pushR_spMap pushR_pullR pushR_one fstD)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp epsR IsTangent IsLieComb IsLieBasis)
open TrivSqZeroExt (inl inr)
open GlobalTheory.SqZero GlobalTheory.LieBaseChange
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {n : ℕ} {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  {v w u : Fin n → (epsR R ⟶ G)}
variable [Smooth G.hom]
namespace GlobalTheory.LieTwo
theorem _root_.solution (hv : ∀ i, IsTangent (v i)) (p q : PrimeSpectrum R) {a b : R}
    (ha : a ∉ p.asIdeal) (hb : b ∉ q.asIdeal) (h₁ : IsLieBasisOver (Localization.Away a) v)
    (h₂ : IsLieBasisOver (Localization.Away b) v) :
    ∃ r, r ∉ p.asIdeal ∧ r ∉ q.asIdeal ∧ IsLieBasisOver (Localization.Away r) v := by
  by_cases haq : a ∈ q.asIdeal
  swap
  · exact ⟨a, ha, haq, h₁⟩
  by_cases hbp : b ∈ p.asIdeal
  swap
  · exact ⟨b, hbp, hb, h₂⟩
  refine ⟨a + b, fun h => ha ((Ideal.add_mem_iff_left _ hbp).1 h),
    fun h => hb ((Ideal.add_mem_iff_right _ haq).1 h), isLieBasisOver_of_expBij ?_⟩
  refine expBij_of_span (s := {algebraMap R _ a, algebraMap R _ b}) ?_ ?_
  · refine Ideal.eq_top_of_isUnit_mem _ (x := algebraMap R _ (a + b)) ?_ ?_
    · rw [map_add]
      exact add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · have := ((isAway_awayHom (R := R) (a + b)).unit).map (inlS R (Localization.Away (a + b)))
      simpa only [IsScalarTower.coe_toAlgHom', AlgHom.commutes] using this
  · rintro _ (rfl | rfl) T _ _ φ hφ <;> rw [AlgHom.commutes] at hφ
    · exact expBij_of_isUnit hv h₁ hφ
    · exact expBij_of_isUnit hv h₂ hφ
end GlobalTheory.LieTwo
