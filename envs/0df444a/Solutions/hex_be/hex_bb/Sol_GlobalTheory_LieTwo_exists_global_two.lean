-- Prove2me | solution 1 for GlobalTheory.LieTwo.exists_global_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:07:48.670135+00:00
-- url     : https://prove2.me/submissions/888f08f6-1341-452b-af83-7c01422cd892

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_f7.hex_d7.Thm_GlobalTheory_LieTwo_exists_away_comb
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_LieTwo_exists_away_two
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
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
variable [Smooth G.hom]
namespace GlobalTheory.LieTwo
theorem _root_.solution (hw : ∀ i, IsTangent (w i)) (hu : ∀ i, IsTangent (u i))
    (p q : PrimeSpectrum R) {a b : R} (ha : a ∉ p.asIdeal) (hb : b ∉ q.asIdeal)
    (h₁ : IsLieBasisOver (Localization.Away a) w) (h₂ : IsLieBasisOver (Localization.Away b) u) :
    ∃ r, r ∉ p.asIdeal ∧ r ∉ q.asIdeal ∧ ∃ v : Fin n → (epsR R ⟶ G), (∀ i, IsTangent (v i)) ∧
      IsLieBasisOver (Localization.Away r) v := by
  by_cases haq : a ∈ q.asIdeal
  swap
  · exact ⟨a, ha, haq, w, hw, h₁⟩
  by_cases hbp : b ∈ p.asIdeal
  swap
  · exact ⟨b, hbp, hb, u, hu, h₂⟩
  let v : Fin n → (epsR R ⟶ G) := fun i => scl (R := R) a (w i) * scl (R := R) b (u i)
  have hv : ∀ i, IsTangent (v i) := fun i => (isTan_iff _).1 (by
    change IsTanOver (R := R) (S := R) (v i)
    rw [IsTanOver, MonObj.comp_mul, IsTanOver.scl ((isTan_iff _).2 (hw i)) a,
      IsTanOver.scl ((isTan_iff _).2 (hu i)) b, mul_one])
  obtain ⟨c, hc, h₃⟩ := exists_away_comb (v := v) hw hu p ha hbp h₁ fun _ => rfl
  obtain ⟨d, hd, h₄⟩ := exists_away_comb (v := v) hu hw q hb haq h₂ fun _ => mul_comm _ _
  obtain ⟨r, h₅, h₆, h₇⟩ := exists_away_two hv p q hc hd h₃ h₄
  exact ⟨r, h₅, h₆, v, hv, h₇⟩
end GlobalTheory.LieTwo
