-- Prove2me | solution 1 for GlobalTheory.TermSize.exists_v_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:22.705962+00:00
-- url     : https://prove2.me/submissions/85c0a823-2bad-476e-8ebe-347e24b59ed3

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Theorems.hex_04.hex_0a.Thm_GlobalTheory_TermSize_coef_sum
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FamFree_eq_of_eq_add_nsmul
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_a0.hex_d0.Thm_GlobalTheory_UT_CoefUnit_exists_fam_coef_val
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_2e.hex_8e.Thm_GlobalTheory_twistBaseChange_of_finrank_sections_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_85.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_tw_of
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.TermSize
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.UT.CoefBasic IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v) {k : ℕ}
variable {Q : D.toPre.X → ℤ} {g : GtPtF D.toPre F} {w : Frm D.toPre F k g.b} {l : D.toPre.X → ℚ} {ω : ℚ}
namespace GlobalTheory.TermSize
theorem _root_.solution (hLL : LL) [CharZero V] [IsAlgClosed F] (hc : IsAdicComplete (maximalIdeal V) V)
    (hQ : QForm.IsQ D.toPre ϖ Q) (hk : 4 ≤ k) (hw : w.IsGen) (hl : GtV hϖ hv g l) (hω : GenV hϖ hv w ω)
    {α₀ : D.toPre.X} {I : Type} [Fintype I] {β : I → D.toPre.SecB k α₀} (hβ : IsBasisB D.toPre β)
    (s : I → Fam D.toPre F k)
    (hs : ∀ i, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α₀) (DegPre.famε k) ((s i).s α₀)
      (D.toPre.famφB α₀) (DegPre.famε k) (β i) (DegPre.prB D.toPre F).left 1) (m : D.toPre.X) :
    ∃ i, v (coef (s i) g w (α₀ + k • m)) ≤
      ((((Q (α₀ + k • m) : ℚ) - Q α₀) / k + l (α₀ + k • m) + ω : ℚ) : WithTop ℚ) := by
  have hT : TwistBaseChangeStatement := GlobalTheory.twistBaseChange_of_finrank_sections_one fun K _ _ P =>
    (hLL.1.globalSectionsRank K P 1 le_rfl).trans (one_pow _)
  have hS := twistBCSpan_of hT
  obtain ⟨t, ht, -, e⟩ := CoefUnit.exists_fam_coef_val hLL hS GlobalTheory.RatioVal.main
    (TWM.tw_of hLL.1.globalFns hS GlobalTheory.RatioVal.main) (GlobalTheory.UnitBallFree.main hLL.1.globalFns hT) V hc ϖ hϖ D Q hQ F v hv k hk g w l ω hw hl hω
    (α₀ + k • m)
  obtain ⟨b, hb, hbt⟩ := exists_comb hϖ hv hβ s hs (ht α₀)
  have e₁ := GlobalTheory.FamFree.eq_of_eq_add_nsmul hLL.1.globalFns t (∑ i, b i • s i) ⟨m, rfl⟩ hbt
  have e₂ : coef t g w (α₀ + k • m) = coef (∑ i, b i • s i) g w (α₀ + k • m) := by
    unfold coef; rw [e₁]
  rw [e₂, coef_sum hw] at e
  by_contra h
  push Not at h
  refine lt_irrefl _ (lt_of_lt_of_eq (AddValuation.map_lt_sum v WithTop.coe_ne_top fun i _ => ?_) e)
  have e₃ : (Q (α₀ + k • m) : ℚ) / k + l (α₀ + k • m) + ω =
      (0 + (Q α₀ : ℚ) / k) + (((Q (α₀ + k • m) : ℚ) - Q α₀) / k + l (α₀ + k • m) + ω) := by ring
  rw [AddValuation.map_mul, e₃, WithTop.coe_add]
  exact (WithTop.add_lt_add_left WithTop.coe_ne_top (h i)).trans_le (add_le_add_left (hb i) _)
end GlobalTheory.TermSize
