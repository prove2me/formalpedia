-- Prove2me | solution 1 for GlobalTheory.RigPullExp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:57.722639+00:00
-- url     : https://prove2.me/submissions/6ec4da8b-3c81-4c32-bb2a-d7f677997aeb

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_38.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SectionNormMultipleAgree
import Theorems.hex_b7.hex_30.Thm_GlobalTheory_RigPullExp_cmp_whisker
import Theorems.hex_fb.hex_bc.Thm_GlobalTheory_RigPullExp_gen_eq
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_ExpUniq_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_bd.hex_cd.Thm_GlobalTheory_GenericCross_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_MixedCross_main
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_NormPullExp_main
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_NormPullExp_twist_val
import Theorems.hex_6f.hex_8b.Thm_GlobalTheory_PullBaseChange_main
import Theorems.hex_8f.hex_f0.Thm_GlobalTheory_PullComb_main
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_PullEveryLevel_expands_pull_every_level
import Theorems.hex_a2.hex_f9.Thm_GlobalTheory_PullExpField_main
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_PullExpField_of_generic
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_cf.hex_26.Thm_GlobalTheory_PullExpLoc_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExp
namespace GlobalTheory.RigPullExp
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (t : SAB H (Sp V)) (P : PELUnif (maximalIdeal V) t) (F : Type) [Field F] [Algebra (FractionRing V) F], letI := H.starRing; ∀ (a : 𝓞 E) (N : ℕ), a * star a = (N : 𝓞 E) → 0 < N → ∀ (k : ℕ), 1 ≤ k → ∀ (σ : LB.Sec (LPow t.G P.U.LG.L (k : ℤ) (TF (R := V) F))) (σ' : P.U.toUnifPre.SecGF F k) (s : Fam P.D.toPre F k) (σ₁ : LB.Sec (LPow t.G P.U.LG.L ((k * N : ℕ) : ℤ) (TF (R := V) F))) (σ₁' : P.U.toUnifPre.SecGF F (k * N)), RigidNormaliserGenerators.SameSec F P.U.toUnifPre k σ σ' → P.U.toUnifPre.ExpandsG F k σ' s → RigidNormaliserGenerators.IsRigPull t.G P.U.LG (t.act.act a) (k : ℤ) ((k * N : ℕ) : ℤ) σ σ₁ → RigidNormaliserGenerators.SameSec F P.U.toUnifPre (k * N) σ₁ σ₁' → ∃ s₁ : Fam P.D.toPre F (k * N), PullAl P.D F P.oD a k N s s₁ ∧ P.U.toUnifPre.ExpandsG F (k * N) σ₁' s₁ := by
  intro V _ _ _ E _ _ _ H t P F _ _ a N hN hN0 k hk σ σ' s σ₁ σ₁' hσ hs hp hσ₁
  letI := H.starRing
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  obtain ⟨u, hu, hc⟩ := GlobalTheory.PullGenG.main hL.globalFns V E H t P a N hN hN0 k
  obtain ⟨α, hα, hc', htw⟩ := hp
  refine GlobalTheory.PullExpField.of_generic hL P.U P.oD a (t.act.act a) k N hk
    (GlobalTheory.PullEveryLevel.expands_pull_every_level hL P a N hN hN0 hk) u hu hc F σ' s hs σ₁' fun y J hJ => ?_
  rw [← SectionScalarValuation.secScal_sval hσ₁ _ y hJ, ← SectionScalarValuation.secScal_sval hσ _ y hJ, Category.id_comp,
    GlobalTheory.NormPullExp.twist_val htw _ y hJ, cmp_whisker,
    gen_eq F hL.globalFns P.U.toUnifPre (t.act.act a) k N hN0 u hu hc α hα hc' y J hJ]
  exact mul_comm _ _
end GlobalTheory.RigPullExp
