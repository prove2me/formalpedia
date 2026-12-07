-- Prove2me | solution 1 for PositivityTheory.ThKF0.schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:11.280694+00:00
-- url     : https://prove2.me/submissions/398b6675-3bc6-4938-a1e9-42297bf18014

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_05.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivarianceStatement
import Definitions.hex_59.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalarStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_d4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularityStatement
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Theorems.hex_d3.hex_55.Thm_PositivityTheory_ThKF0_isStd_ne_one
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_80.hex_4b.Thm_GlobalTheory_T_heisenberg_commuting_operator_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
variable {d d₁ d₂ : Darboux B κ} {e e' : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)}
namespace PositivityTheory.ThKF0
theorem _root_.solution (hψ : IsStd ψ) (d : Darboux B κ) (T : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ))
    (h1 : ∀ Φ ∈ schA F κ, T Φ ∈ schA F κ) (h2 : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ)
    (h3 : ∀ w, ∀ Φ ∈ schA F κ, T (d.rho ψ w Φ) = d.rho ψ w (T Φ)) : ∃ a : ℂ, ∀ Φ ∈ schA F κ, T Φ = a • Φ :=
  GlobalTheory.T.heisenberg_commuting_operator_scalar F κ ψ hψ.1 (isStd_ne_one hψ) hψ.2.1 T h1 h2 fun w Φ hΦ => by
    obtain ⟨w', rfl⟩ := d.e.surjective w
    exact h3 w' Φ hΦ
end PositivityTheory.ThKF0
