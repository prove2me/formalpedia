-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsExist.exists_torsVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:00.159393+00:00
-- url     : https://prove2.me/submissions/bda0e1fd-7932-4c3d-b9cf-ca7662b81744

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_1b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSection
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ee.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVDesc
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_71.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChange
import Theorems.hex_57.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_exists_mulGen
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_val_ne_zero
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_da.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_left_pow
import Theorems.hex_61.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_one_left
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
open GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
theorem _root_.solution {P : RigLB G} (c : CubicalStr G P) (hs : P.IsSymmetric) {n : ℕ} (s : Out.H0 P.L n) {F : Type} [Field F]
    {b : Sp F ⟶ S} (y : Over.mk b ⟶ G) {N : ℕ} (hN : 1 ≤ N) (hy : y ^ N = 1) : ∃ T : F, TorsVal P s y N T := by
  obtain ⟨w, hw⟩ := exists_mulGen c hs N
  have z : Sp F := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F)
  obtain ⟨i₀, h₀⟩ := exists_chart P.isLB ((1 : Over.mk b ⟶ G).left z)
  obtain ⟨i, hi⟩ := exists_chart P.isLB (y.left z)
  have e₁ : (1 : Over.mk b ⟶ G).left ≫ ((𝟙 G : G ⟶ G) ^ N).left = (1 : Over.mk b ⟶ G).left := by
    rw [left_pow, one_pow]
  have e₂ : b ≫ eSec G = (1 : Over.mk b ⟶ G).left := (one_left (Over.mk b)).symm
  have m₁ : (1 : Over.mk b ⟶ G).left z ∈ LB.wchart P.L (![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] : Fin 2 → _) ![i₀, i₀] := by
    refine Set.mem_iInter.2 fun k => ?_
    fin_cases k
    · show (((1 : Over.mk b ⟶ G).left ≫ ((𝟙 G : G ⟶ G) ^ N).left) z) ∈ P.L.U i₀
      rw [e₁]; exact h₀
    · exact h₀
  have m₂ : b z ∈ LB.wchart P.L (K := PUnit) (fun _ => eSec G) (fun _ => i₀) := by
    refine Set.mem_iInter.2 fun _ => ?_
    show (b ≫ eSec G) z ∈ P.L.U i₀
    rw [e₂]; exact h₀
  have n₁ := val_ne_zero _ _ (w.s ![i₀, i₀]) ((top_le_iff_mem _ _ z).2 m₁)
  have n₂ := val_ne_zero (X := (𝟙_ (Over S)).left) b _ (P.rig.s fun _ => i₀) ((top_le_iff_mem _ _ z).2 m₂)
  refine ⟨valF y.left _ (s.f fun _ => i) ^ (N ^ 2) * valF y.left _ (w.s ![i₀, i]).val ^ n /
    (valF (1 : Over.mk b ⟶ G).left _ (w.s ![i₀, i₀]).val *
        valF (X := (𝟙_ (Over S)).left) b _ (P.rig.s fun _ => i₀).val ^ (N ^ 2)) ^ n, hN, hy, w, i₀, i, hw,
    (top_le_iff_mem _ _ z).2 h₀, (top_le_iff_mem _ _ z).2 hi, ?_⟩
  exact div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero n₁ (pow_ne_zero _ n₂)))
end GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
