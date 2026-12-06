-- Prove2me | solution 1 for GlobalTheory.FockDensity.dense_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:05.568174+00:00
-- url     : https://prove2.me/submissions/26290782-220a-4658-995b-dd82d212a1b3

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_1b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCreationAnnihilationWordLeNumberOperatorPowStatement
import Definitions.hex_fa.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylNumberOperatorCommutationStatement
import Definitions.hex_89.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowSubCreationVacuumFockBoundStatement
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroAtOneOfIteratedDerivsVanishOfGrowthStatement
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_74.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFramesStatement
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_FockDensity_aE_eq_zero
import Theorems.hex_4f.hex_2b.Thm_GlobalTheory_FockDensity_inner_translate
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_80.hex_40.Thm_GlobalTheory_RealWeil_Good_inversion
import Theorems.hex_bb.hex_8c.Thm_GlobalTheory_RealWeil_Osc_good_of_sm
import Theorems.hex_bb.hex_d7.Thm_GlobalTheory_RealWeil_Osc_intw_integrable
import Theorems.hex_6b.hex_27.Thm_GlobalTheory_RealWeil_Osc_proj_proj
import Theorems.hex_24.hex_80.Thm_GlobalTheory_T_vacuumProjector_range_annihilated
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDensity
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped RealInnerProductSpace Real ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : B →L[ℂ] H}
  {S : Submodule ℂ B}
set_option linter.unusedSectionVars false
variable (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖)
  (hS : ∀ f ∈ S, Sm ρ f) (hD : ∀ v, ∀ f ∈ S, dH ρ v f ∈ S)
include hJ hΦ
namespace GlobalTheory.FockDensity
theorem _root_.solution (hρ : ∀ w, ∀ f ∈ S, ρ w f ∈ S) (hP : ∀ f ∈ S, proj h f ∈ S) (K : Submodule ℂ S)
    (hK : ∀ z, ∀ x ∈ K, cE J hS hD z x ∈ K) (hK0 : ∀ v, (∀ z, aE J hS hD z v = 0) → v ∈ K) (f : S) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g ∈ K, ‖Φ (f - g)‖ < δ := by
  let K' := K.map ((Φ : B →ₗ[ℂ] H) ∘ₗ S.subtype)
  have hf : Φ f ∈ K'.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    have g := Osc.good_of_sm hJ h (hS _ f.2)
    have e := ((innerSL ℂ y).comp Φ).integral_comp_comm (Osc.intw_integrable h (Osc.proj_proj hJ h) g)
    rw [g.inversion hJ] at e
    refine e.symm.trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_))
    let v : S := ⟨proj h (ρ (-w) f), hP _ (hρ _ _ f.2)⟩
    have ha : ∀ z, aE J hS hD z v = 0 := fun z =>
      (aE_eq_zero hS hD z v).2 (GlobalTheory.T.vacuumProjector_range_annihilated V B J ρ hJ h _ z)
    exact inner_translate hJ h hΦ hS hD K hK (hK0 v ha) ha
      (fun x hx => (Submodule.mem_orthogonal' _ _).1 hy _ ⟨x, hx, rfl⟩) w
  obtain ⟨_, ⟨g, hg, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hf δ hδ
  exact ⟨g, hg, by rwa [map_sub, ← dist_eq_norm]⟩
end GlobalTheory.FockDensity
