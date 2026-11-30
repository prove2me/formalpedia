-- Prove2me | solution 1 for GlobalTheory.LieTwo.isLieBasis_bcVec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:02:15.488273+00:00
-- url     : https://prove2.me/submissions/23bdecf0-5b47-4f57-a31e-0df956b68c0d

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_b0.hex_dd.Thm_GlobalTheory_LieBaseChange_isLieBasis_bcVec_of
import Theorems.hex_76.hex_75.Thm_GlobalTheory_LieBaseChange_isTan_iff_mem
import Theorems.hex_4f.hex_9a.Thm_GlobalTheory_LieBaseChange_pushR_prodPts
import Theorems.hex_ad.hex_52.Thm_GlobalTheory_SqZero_comp_eq_one_of_mem_redKer
import Theorems.hex_0d.hex_43.Thm_GlobalTheory_SqZero_isLieBasisOver_self
import Theorems.hex_3f.hex_76.Thm_GlobalTheory_SqZero_mem_redKer_of_section
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_SqZero_prodPts_eq_lieExp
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
namespace GlobalTheory.LieTwo
theorem _root_.solution (hv : ∀ i, IsTangent (v i)) :
    IsLieBasis (bcVec S v) ↔ IsLieBasisOver S v := by
  refine ⟨fun h => ⟨fun s s' e => ?_, fun x hx => ?_⟩, fun h => isLieBasis_bcVec_of hv h.1
    fun y hy => h.2 y (comp_eq_one_of_mem_redKer hy _ fun a ha => ha)⟩
  · refine (isLieBasisOver_self h).1 s s' (pushR_inj G ?_)
    rw [tanExp, tanExp, ← prodPts_eq_lieExp, ← prodPts_eq_lieExp, pushR_prodPts, pushR_prodPts]
    exact e
  · obtain ⟨c, hc, -⟩ := h.2 (pullR (R' := S) G x) ((isTan_iff _).1 ((isTan_iff_mem G _).2 (by
      rw [pushR_pullR]
      exact mem_redKer_of_section _ (inlS R S) (fun _ => rfl) hx)))
    refine ⟨c, ?_⟩
    rw [tanExp, ← pushR_prodPts, ← (isLieComb_iff _ _ _).1 hc, pushR_pullR]
end GlobalTheory.LieTwo
