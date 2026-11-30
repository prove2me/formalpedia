-- Prove2me | solution 1 for GlobalTheory.BlockProdEx.exists_blockProd_mem_harmA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:45:47.235849+00:00
-- url     : https://prove2.me/submissions/09f21246-bad1-435b-b4ca-c2f51367210d

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_c0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBlockProductMemIntegralHarmonic
import Theorems.hex_81.hex_d2.Thm_GlobalTheory_BlockProdEx_minorMonomial_map
import Theorems.hex_f3.hex_08.Thm_GlobalTheory_BlockProdEx_minorMonomial_coeff_mem
import Theorems.hex_94.hex_7a.Thm_GlobalTheory_BlockProdEx_minorMonomial_ne_zero
import Theorems.hex_6f.hex_b0.Thm_GlobalTheory_BlockProdEx_minorMonomial_mem_harmonic
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_BlockProdEx_minorMonomial_rowInvariant
import Theorems.hex_31.hex_d4.Thm_GlobalTheory_BlockProdEx_minorMonomial_rowDegree
import Theorems.hex_5c.hex_fe.Thm_GlobalTheory_BlockProdEx_minorMonomial_isHomogeneous
import Theorems.hex_c1.hex_85.Thm_GlobalTheory_BlockProdEx_minors_polynomial_coefficient_norm_le_pow
import Theorems.hex_c9.hex_b8.Thm_GlobalTheory_BlockProdEx_exists_cols
import Theorems.hex_22.hex_83.Thm_GlobalTheory_BlockProdEx_sum_mult_le
import Theorems.hex_40.hex_fd.Thm_GlobalTheory_BlockProdEx_isBlockProd_minorsP
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2d.hex_7a.Thm_GlobalTheory_MvPoly_l1Norm_map
import Theorems.hex_89.hex_97.Thm_GlobalTheory_ThetaClaimsCompare_antitone_trunc
import Theorems.hex_0f.hex_6e.Thm_GlobalTheory_ThetaClaimsCompare_df_trunc
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_ThetaClaimsCompare_harmA_trunc
import Theorems.hex_37.hex_60.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_coeff_mem
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_map
import Theorems.hex_8d.hex_4b.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_mem_harmonic
import Theorems.hex_03.hex_ab.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_ne_zero
import Theorems.hex_5b.hex_4d.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_rowDegree
import Theorems.hex_64.hex_e4.Thm_GlobalTheory_ThetaClaimsCompare_minorMonomial_rowInvariant
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_ThetaClaimsCompare_not_inPsi_conjugate
import Theorems.hex_4d.hex_11.Thm_GlobalTheory_isHomogeneous_of_rowDeg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.BlockProdEx
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.BlockProdEx
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (c : Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), (∀ τ i k, i ≤ k → a (τ, k) ≤ a (τ, i)) → I2.PT.f E * (Dw.p + Dw.q) * (Dw.p + Dw.q + 1) ≤ 2 * n → ∃ P : MvPolynomial (LtN Dw n) c.F, P ∈ harmA c a n ∧ IsBlockProd P ∧ P.totalDegree = Formalism.L2.Pj.DF Dw a ∧ ∀ σ : c.F →+* ℂ, ∑ m ∈ P.support, ‖σ (P.coeff m)‖ ≤ ((Dw.p + Dw.q : ℕ) : ℝ) ^ Formalism.L2.Pj.DF Dw a := by
  intro E _ _ _ H Dw l c a n ha hn
  obtain ⟨e, he⟩ := exists_cols Dw.mult n ((sum_mult_le Dw).trans hn)
  let col : ∀ σ, ∀ s : Fin (Dw.mult σ), Fin (s + 1) → Fin n := fun σ s j => e ⟨⟨σ, s⟩, j⟩
  let b : (E →+* ℂ) → ℕ → ℕ := fun τ i => ThetaClaimsCompare.trunc Dw a (τ, i)
  have hinj : ∀ σ s, Function.Injective (col σ s) :=
    fun σ s j j' h => eq_of_heq (Sigma.mk.inj_iff.1 (he h)).2
  have hdis : ∀ τ, InPsi H τ → ∀ s s' i j, col τ s i ≠ col (ComplexEmbedding.conjugate τ) s' j := by
    intro τ h s s' i j hij
    have h1 : τ = ComplexEmbedding.conjugate τ := congrArg (fun x => x.1.1) (he hij)
    exact ThetaClaimsCompare.not_inPsi_conjugate h (h1 ▸ h)
  have hdeg : RowDeg Dw.mult n c.F b (minorsP Dw.mult n col c.F b) :=
    minorMonomial_rowDegree _ _ _ _ _ (ThetaClaimsCompare.antitone_trunc fun τ i j hij => ha τ i j hij)
      fun τ => if_neg (lt_irrefl _)
  have hne := minorMonomial_ne_zero Dw.mult n c.F col hinj b
  have hD : (minorsP Dw.mult n col c.F b).totalDegree = Formalism.L2.Pj.DF Dw a := by
    rw [← ThetaClaimsCompare.df_trunc]
    exact (isHomogeneous_of_rowDeg hdeg).totalDegree hne
  refine ⟨minorsP Dw.mult n col c.F b, ?_, isBlockProd_minorsP Dw c.F e he b, hD, fun σ => ?_⟩
  · rw [← ThetaClaimsCompare.harmA_trunc]
    exact ⟨⟨minorMonomial_mem_harmonic _ _ _ _ _ _ hdis _, minorMonomial_rowInvariant _ _ _ _ _, hdeg⟩, minorMonomial_coeff_mem _ _ _ _ _ _⟩
  · rw [← MvPoly.l1Norm_map, minorMonomial_map, ← hD, (minorMonomial_isHomogeneous Dw.mult n c.F col b).totalDegree hne]
    refine minors_polynomial_coefficient_norm_le_pow _ _ _ _ _ fun τ => ?_
    unfold Datum.mult
    split_ifs <;> omega
end GlobalTheory.BlockProdEx
