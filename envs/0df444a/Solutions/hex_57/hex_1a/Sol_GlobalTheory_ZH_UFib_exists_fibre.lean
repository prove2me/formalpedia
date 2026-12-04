-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.exists_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:56.441908+00:00
-- url     : https://prove2.me/submissions/f77b88d3-39a2-4ca3-838c-5ad084d2d63c

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChangeStatement
import Definitions.hex_38.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumOfTorusCoordsStatement
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMapsStatement
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrincipalPolarisationAbelianFibreStatement
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtChartsStatement
import Definitions.hex_d0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPullbackMulGeneratorStatement
import Definitions.hex_07.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLinCombIffPullbackMulGeneratorStatement
import Definitions.hex_41.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnitStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPurePullbackSectionMulWeightGeneratorStatement
import Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReductionStatement
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_79.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyGeometricSpecialFibreUniformised
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c9.hex_e1.Thm_GlobalTheory_T_exists_affine_refinement_splitExtCharts
import Theorems.hex_03.hex_66.Thm_GlobalTheory_T_exists_gtDatum_of_torusCoords
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_86.hex_83.Thm_GlobalTheory_ZH_npw_isLB
import Theorems.hex_6d.hex_3b.Thm_P2M_GlobalTheory_T_exists_gtDatum_baseChange_maps__8475a7533d49
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (e : ℕ)
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (k : Type) [Field k]
    (f : Sp k ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (N : ℕ) :
    ∃ (Φ : FibPre k) (r₀ : Φ.G.left ⟶ (thickObj R I e G).left) (xe : Φ.E.X ≃+ D.X) (π : Φ.E.B.left ⟶ D.P.A.left),
      IsGrpPullback Φ.G (thickObj R I e G) f r₀ ∧ IsGrpPullback Φ.E.B D.P.A (f ≫ thick R I e) π ∧
      Φ.D.q.left ≫ π = r₀ ≫ g.pG.left ∧
      (∀ χ, LBIso (Φ.E.O χ).L (LB.LinComb D.P.L (fun a => π ≫ D.Oφ (𝟙 D.P.A) (xe χ) a) Oε)) ∧
      (∀ χ, GenWt Φ.D.i (LB.pullGen D.P.L _ _ (g.t (xe χ)) r₀) χ) ∧ Nonempty (ChartPull Φ.N₀ (npw D.P.L N) π) := by
  obtain ⟨E, xe, d, π, h₁, h₂, h₃, h₄⟩ := GlobalTheory.T.exists_gtDatum_of_torusCoords R I D e G g
  obtain ⟨E', xe', d', π', k₁, k₂, k₃, k₄⟩ := GlobalTheory.T.exists_gtDatum_baseChange_maps' _ _ f E _ d
  obtain ⟨N₀, n₁, n₂, n₃, n₄⟩ := GlobalTheory.T.exists_affine_refinement_splitExtCharts _ E' _ (npw D.P.L N) (npw_isLB D.P.isLB N) (π' ≫ π)
  choose ch hch using n₃
  have : IsCommMonObj (thickObj R I e G) := Functor.isCommMonObj_obj
  have : IsCommMonObj ((Over.pullback f).obj (thickObj R I e G)) := Functor.isCommMonObj_obj
  have hp := isGrpPullback_pullback (thickObj R I e G) f
  refine ⟨{ E := E', G := (Over.pullback f).obj (thickObj R I e G), D := d', N₀ := N₀, isLB := n₁, aff := n₂,
            ch := ch, le := hch }, pullback.fst _ f, xe'.trans xe, π' ≫ π, hp, k₁.comp h₁, ?_, fun χ => ?_,
    fun χ Z τ y z J hJ => ?_, n₄⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) k₂).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)))
  · exact (k₃ χ).trans (E'.O χ).isLB (pull_isLB (E.O _).isLB _) (DVR.linComb_isLB _ D.P.isLB _ _)
      ((h₃ (xe' χ)).chartPull (Geo.Tor.chartPullPull _ π' π' rfl)
        (chartPullSame D.P.L _ _ Oε π' fun a => Category.assoc _ _ _))
  · obtain ⟨τ₀, t₁, t₂⟩ := k₄ Z τ
    have e₁ := hp.2 Z (τ ≫ d'.i) y (τ₀ ≫ d.i) (pushPt hp.1.w y) t₁ rfl
    have e₂ := h₄ (xe' χ) _ τ₀ (pushPt hp.1.w y) z J hJ
    rw [e₁] at e₂
    exact (val_pull hJ _ _ _).trans (e₂.trans (congrArg₂ (· * ·) (t₂ χ z) (val_pull hJ _ _ _).symm))
end GlobalTheory.ZH.UFib
