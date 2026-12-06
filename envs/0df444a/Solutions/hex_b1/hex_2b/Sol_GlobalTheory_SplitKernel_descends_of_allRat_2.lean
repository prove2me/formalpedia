-- Prove2me | solution 2 for GlobalTheory.SplitKernel.descends_of_allRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:21.62613+00:00
-- url     : https://prove2.me/submissions/39c99a05-a533-491b-9426-bc44f553229c

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_d6.hex_f2.Thm_GlobalTheory_SplitKernel_pow_eq_one_iff_of_push
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open GlobalTheory GlobalTheory.SplitKernel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.SplitKernel
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {V K : Type} [CommRing V] [Field K] [Algebra V K] {x : Sp K ⟶ Xo.X}
    {G : SAB H (Sp V)} {t' : SAB H (Sp K)} (m1 : SABMap t' Xo.univ.t x) (m2 : SABMap t' G (spMap (algebraMap V K)))
    {M : ℕ} (hM : AllRat Xo x M) {Ω : Type} [Field Ω] [Algebra V Ω] (ψ : K →+* Ω)
    (hψ : ψ.comp (algebraMap V K) = algebraMap V Ω) (w : Over.mk (spMap (algebraMap V Ω)) ⟶ G.G) (hw : w ^ M = 1) :
    ∃ a : Sp K ⟶ G.G.left, w.left = spMap ψ ≫ a := by
  have ht : spMap ψ ≫ spMap (algebraMap V K) = spMap (algebraMap V Ω) := by
    rw [← hψ, ← Spec.map_comp]; rfl
  have e : w.left ≫ G.G.hom = spMap ψ ≫ spMap (algebraMap V K) := (Over.w w).trans ht.symm
  let w' : Over.mk (spMap ψ) ⟶ t'.G := Over.homMk (m2.cart.1.lift _ _ e) (m2.cart.1.lift_snd _ _ _)
  have h2 : w'.left ≫ m2.φ = w.left := m2.cart.1.lift_fst _ _ _
  have hw' := (pow_eq_one_iff_of_push ht m2.cart h2 M).2 hw
  let w₁ : ptO Xo (spMap ψ ≫ x) ⟶ Xo.univ.t.G := Over.homMk (w'.left ≫ m1.φ) (by
    rw [Category.assoc, m1.cart.1.w, ← Category.assoc, Over.w w']; rfl)
  obtain ⟨a, ha⟩ := hM Ω ψ w₁ ((pow_eq_one_iff_of_push (x := w₁) rfl m1.cart rfl M).1 hw')
  have e₁ : a.left ≫ Xo.univ.t.G.hom = 𝟙 _ ≫ x := (Over.w a).trans (Category.id_comp _).symm
  refine ⟨m1.cart.1.lift _ _ e₁ ≫ m2.φ, ?_⟩
  rw [← h2, ← Category.assoc]
  congr 1
  refine m1.cart.1.hom_ext ?_ ?_
  · rw [Category.assoc, IsPullback.lift_fst]; exact ha
  · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id]; exact Over.w w'
end GlobalTheory.SplitKernel
