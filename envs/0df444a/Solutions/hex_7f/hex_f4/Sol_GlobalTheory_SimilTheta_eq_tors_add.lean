-- Prove2me | solution 1 for GlobalTheory.SimilTheta.eq_tors_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:03.307132+00:00
-- url     : https://prove2.me/submissions/88d56214-c169-4b5f-a5f7-ffff5ab46bc6

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_86.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLevelIffAut
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRepresentativesModSimilitudeTransposeStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicCoordSimilitudeThetaProductStatement
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaCharLevelOneAndHolomorphicParameterStatement
import Definitions.hex_aa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaGeneratorPullbackMulConstInFramesStatement
import Definitions.hex_64.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeGeneratorEqExpInFramesStatement
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaUniformisationFrameEqAutomorphyMulStatement
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MulTransposeEqOfTransposeMulEq
import Definitions.hex_21.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasis
import Theorems.hex_4f.hex_ae.Thm_GlobalTheory_SimilTheta_mul_transpose_eq
import Theorems.hex_5c.hex_00.Thm_GlobalTheory_SimilTheta_lat_add
import Theorems.hex_d3.hex_7d.Thm_GlobalTheory_SimilTheta_lat_sum
import Theorems.hex_36.hex_4f.Thm_GlobalTheory_SimilTheta_lat_zsmul
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilTheta
variable {g : ℕ} (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L g)
omit x u
namespace GlobalTheory.SimilTheta
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} {al : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hal : al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) (t : Fin 4 → Fin g → ℂ)
    (k n d e : Fin 4 → Fin g → ℤ)
    (h : ∀ c, ∑ r, al r c • t r = lat τ (k c + ∑ r, al r c • d r) (n c + ∑ r, al r c • e r)) (r : Fin 4) :
    t r = tors τ al m k n r + lat τ (d r) (e r) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∀ c, lat τ (k c) (n c) = ∑ r, al r c • (t r - lat τ (d r) (e r)) := fun c => by
    simp only [smul_sub, Finset.sum_sub_distrib, h, lat_add, lat_sum, lat_zsmul, add_sub_cancel_right]
  have h2 : ∀ v : Fin 4 → Fin g → ℂ, ∑ c, al r c • ∑ r', al r' c • v r' = (m : ℂ) • v r := fun v => by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ r', ∑ c, (al r c * al r' c) • v r' = if r = r' then (m : ℤ) • v r' else 0 := fun r' => by
      have := congrFun (congrFun (mul_transpose_eq hm hal) r) r'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
      rw [← Finset.sum_smul, this]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  rw [tors]
  simp only [h1]
  rw [h2, smul_smul, inv_mul_cancel₀ hmc, one_smul, sub_add_cancel]
end GlobalTheory.SimilTheta
