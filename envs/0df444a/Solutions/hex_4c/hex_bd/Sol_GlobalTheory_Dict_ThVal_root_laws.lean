-- Prove2me | solution 1 for GlobalTheory.Dict.ThVal.root_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:37:43.710022+00:00
-- url     : https://prove2.me/submissions/68fd27e4-238c-4338-bec5-a604cb14e952

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_17.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueExistsUniqueOfChartIndependence
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_7d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HarmonicConnectionValueEqPolynomialDerivativeStatement
import Definitions.hex_4d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SectionsReadAsTranslatesAtScaledPointStatement
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalTheta
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_Dict_ThVal_level_mem
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThVal
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}
namespace GlobalTheory.Dict.ThVal
theorem _root_.solution (l : Geo.Tor.Level H) (L : Lt E r) (Y : Fin r → E) (h1 : ∀ t ∈ l.Mb, t • Y ∈ L) (j : ℕ)
    (hj : ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • Y = (2 * l.M) • u) :
    (∀ s ∈ l.Mb ^ 2, s • ((l.M : E)⁻¹ • Y) ∈ L) ∧
      ∃ u ∈ L, (l.M ^ 2 : ℕ) • ((l.M : E)⁻¹ • Y) = (2 : ℕ) • u := by
  have hM : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  have key : ∀ (N N' : ℕ), (N : E) ≠ 0 → N * N' = 2 * l.M → ∀ I : Ideal (𝓞 E), l.Mb ⊔ I = ⊤ →
      ∀ K : Ideal (𝓞 E), K * I ≤ l.Mb * Ideal.span {(N : 𝓞 E)} → ∀ s ∈ K, s • ((N : E)⁻¹ • Y) ∈ L := by
    intro N N' hN hNN I hI K hK
    let J : Ideal (𝓞 E) := L.comap (LinearMap.toSpanSingleton (𝓞 E) _ ((N : E)⁻¹ • Y))
    have hJ1 : l.Mb ^ j ≤ J := by
      intro s hs
      obtain ⟨u, hu, e⟩ := hj s hs
      show s • ((N : E)⁻¹ • Y) ∈ L
      rw [smul_comm, e, ← hNN, mul_smul, ← Nat.cast_smul_eq_nsmul E N, smul_smul, inv_mul_cancel₀ hN, one_smul]
      exact nsmul_mem hu _
    have hJ2 : l.Mb * Ideal.span {(N : 𝓞 E)} ≤ J := by
      refine Ideal.mul_le.2 fun s hs t ht => ?_
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 ht
      show (s * (w * (N : 𝓞 E))) • ((N : E)⁻¹ • Y) ∈ L
      rw [← _root_.mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E N, smul_smul,
        mul_inv_cancel₀ hN, one_smul]
      exact h1 _ (l.Mb.mul_mem_right w hs)
    have hc : l.Mb ^ j ⊔ I = ⊤ := Ideal.pow_sup_eq_top hI
    have : K ≤ J := by
      calc K = K * (l.Mb ^ j ⊔ I) := by rw [hc, Ideal.mul_top]
        _ = K * l.Mb ^ j ⊔ K * I := Ideal.mul_sup _ _ _
        _ ≤ J := sup_le (Ideal.mul_le_right.trans hJ1) (hK.trans hJ2)
    exact fun s hs => this hs
  refine ⟨key l.M 2 hM (mul_comm _ _) _ l.coprime _ (by rw [← l.prod, pow_two, _root_.mul_assoc]), ?_⟩
  have h2 : l.Mb ⊔ Ideal.span {((2 : ℕ) : 𝓞 E)} = ⊤ := by
    obtain ⟨k, hk⟩ := l.odd
    rw [Ideal.eq_top_iff_one]
    have e : (1 : 𝓞 E) = (l.M : 𝓞 E) + (-(k : 𝓞 E)) * ((2 : ℕ) : 𝓞 E) := by rw [hk]; push_cast; ring
    rw [e]
    exact Submodule.add_mem_sup (level_mem l) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have h3 := key 2 l.M (by norm_num) rfl _ h2 l.Mb le_rfl _ (level_mem l)
  refine ⟨_, h3, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E,
    smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp
end GlobalTheory.Dict.ThVal
