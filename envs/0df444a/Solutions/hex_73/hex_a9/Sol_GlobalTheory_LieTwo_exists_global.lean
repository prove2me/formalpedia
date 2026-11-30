-- Prove2me | solution 1 for GlobalTheory.LieTwo.exists_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:22:49.576424+00:00
-- url     : https://prove2.me/submissions/45f46cf1-f2ae-47e2-a808-c551a6ae2368

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_8c.hex_c0.Thm_GlobalTheory_LieTwo_isLieBasis_bcVec_iff
import Theorems.hex_76.hex_75.Thm_GlobalTheory_LieBaseChange_isTan_iff_mem
import Theorems.hex_41.hex_bd.Thm_GlobalTheory_LieBaseChange_pushR_bcVec
import Theorems.hex_3a.hex_2e.Thm_GlobalTheory_LieComb_isLieBasis_iff_isUnit_det
import Theorems.hex_09.hex_28.Thm_GlobalTheory_LieComb_tanExp_single
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ad.hex_52.Thm_GlobalTheory_SqZero_comp_eq_one_of_mem_redKer
import Theorems.hex_b9.hex_5a.Thm_GlobalTheory_SqZero_exists_res_eq
import Theorems.hex_f8.hex_9a.Thm_GlobalTheory_SqZero_isAway_awayHom
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_SqZero_scl_tanExp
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution {a : R} {e : Fin n → (epsR (Localization.Away a) ⟶
      (Over.pullback (fB R (Localization.Away a))).obj G)} (he : IsLieBasis e) :
    ∃ w : Fin n → (epsR R ⟶ G), (∀ i, IsTangent (w i)) ∧
      IsLieBasisOver (Localization.Away a) w := by
  have hρ := isAway_awayHom (R := R) a
  choose N w hw hres using fun i => exists_res_eq hρ (w' := pushR G (e i))
    (comp_eq_one_of_mem_redKer ((isTan_iff_mem G _).1 ((isTan_iff _).2 (he.1 i))) _ fun a ha => ha)
  have hw' : ∀ i, IsTangent (G := G) (w i) := fun i => (isTan_iff _).1 (hw i)
  refine ⟨w, hw', (isLieBasis_bcVec_iff hw').1 ?_⟩
  have key := (LieComb.isLieBasis_iff_isUnit_det he
    (Matrix.diagonal fun i => awayHom R a a ^ N i)).2 (by
      rw [Matrix.det_diagonal]
      exact IsUnit.prod_univ_iff.2 fun i => hρ.unit.pow _)
  convert key using 2 with i
  have e₁ : (Matrix.diagonal fun i => awayHom R a a ^ N i) i = fun j =>
      (Pi.single i (1 : Localization.Away a) : Fin n → Localization.Away a) j * awayHom R a a ^ N i := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Matrix.diagonal_apply_ne' _ hj, Pi.single_eq_of_ne hj]
  rw [e₁, ← scl_tanExp, LieComb.tanExp_single he.1]
  refine pushR_inj G ?_
  rw [pushR_bcVec, scl, pushR_spMap]
  refine Eq.trans ?_ ((hres i).trans ?_)
  · congr 2
    refine DualNumber.algHom_ext ?_
    ext <;> simp [ReciprocityTheory.ChartRestriction.G.Chart.dualMapA, ReciprocityTheory.ChartRestriction.G.Chart.dualMapR]
  · congr 2
end GlobalTheory.LieTwo
