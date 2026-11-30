-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.inv_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:46:17.62758+00:00
-- url     : https://prove2.me/submissions/a989e300-6825-49c9-9f36-afe6376e52de

import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_CoreStatements_ThetaDilations_SqPosOfNe
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_2e.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatumStatement
import Definitions.hex_59.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MobiusActionUpperHalfPlaneStatement
import Definitions.hex_19.hex_bf.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SL2BruhatDecompositionIdentitiesStatement
import Definitions.hex_34.hex_e4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanGaussianFourierStatement
import Definitions.hex_60.hex_12.Def_Development_WeilBound_CoreStatements_ThetaDilations_ProdRho
import Theorems.hex_44.hex_ac.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_good_ex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d4.hex_30.Thm_GlobalTheory_T_mobius_action_upper_half_plane
import Theorems.hex_68.hex_36.Thm_GlobalTheory_T_weil_representation_quadratic_datum
import Theorems.hex_3a.hex_4f.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_impl_uniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F)), lf.IsAddHaarMeasure → lf (Oh F) = 1 → ∀ ψ : AddChar (A F) ℂ, IsStdChar F ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → ∀ 𝒟 : ((ι → A F) → ℂ) → (InfinitePlace F → ℂ) → ℂ, (∀ φ τ, SB φ → (∀ w, 0 < (τ w).im) → (∀ b : F, 𝒟 (opU ψ (hf F) (Bf B) (algebraMap F (A F) b) φ) (fun w => τ w + (ρ w b : ℝ)) = 𝒟 φ τ) ∧ (∀ a : F, a ≠ 0 → 𝒟 (opD 1 (algebraMap F (A F) a) φ) (fun w => ((ρ w a : ℝ) : ℂ) ^ 2 * τ w) = 𝒟 φ τ) ∧ (cG B ρ P τ * 𝒟 (fou (chiB ψ (Bf B)) (muF B lf) φ) (fun w => -(τ w)⁻¹) = 𝒟 φ τ) ∧ ∀ c : ℂ, 𝒟 (c • φ) τ = c * 𝒟 φ τ) → ∀ (γ : SL(2, F)) T, Impl ψ (hf F) (Bf B) (muF B lf) (Matrix.SpecialLinearGroup.map (algebraMap F (A F)) γ) T → ∀ φ τ, SB φ → (∀ w, 0 < (τ w).im) → wt M (mob ρ γ τ) * ‖𝒟 (T φ) (mob ρ γ τ)‖ = wt M τ * ‖𝒟 φ τ‖ := by
  intro F _ _ _ _ lf hlf h1 ψ hψ ι _ _ M B ρ P hQ 𝒟 hD γ T hT φ τ hφ hτ
  have H := GlobalTheory.T.weil_representation_quadratic_datum F lf hlf h1 ψ hψ ι B hQ.2.2.1 hQ.2.2.2.1
  obtain ⟨T₀, a1, a2⟩ := good_ex hlf h1 hψ hQ hD γ
  obtain ⟨c, hc, e⟩ := impl_uniq H a1 hT
  rw [e φ hφ, (hD _ _ (a1.1 φ hφ) fun w => ((GlobalTheory.T.mobius_action_upper_half_plane F ρ τ hτ).1 γ w).2).2.2.2, norm_mul, hc, one_mul]
  exact a2 φ τ hφ hτ
end PositivityTheory.PlacePermOperatorBicommutantSpan
