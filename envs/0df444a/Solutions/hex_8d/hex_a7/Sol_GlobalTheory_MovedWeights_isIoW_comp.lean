-- Prove2me | solution 1 for GlobalTheory.MovedWeights.isIoW_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:38.327821+00:00
-- url     : https://prove2.me/submissions/347f395e-2af7-401f-9519-1d0c94f3e9a8

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_e4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftInfinityTypesAtRealPlace
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_f3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientConjugateThetaForm
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MovedWeights
namespace GlobalTheory.MovedWeights
theorem _root_.solution {D : D7} {V W : HSp D} {S' : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel W S'} {c : CoefA V}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {pt pt' : PolF D W.rank V.rank → (WO V W → ℂ)}
    {Δ Δ' : PolF D W.rank V.rank} {io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D W.rank V.rank}
    (h : IsIoW θ M c ω pt Δ io) (L : Module.End ℂ (PolF D W.rank V.rank)) (a : ℂ) (hL : ∀ P, pt' (L P) = a • pt P)
    (hΔ : L Δ = Δ') : IsIoW θ M c ω pt' Δ' (io.compr₂ L) := by
  obtain ⟨h1, h2, v, w, hv, hw, h3⟩ := h
  refine ⟨fun u hu x w => ?_, fun τ k hk v u hu w => ?_, v, w, hv, hw, ?_⟩
  · rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, hL, hL, map_smul, h1 u hu]
  · rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, hL, hL, map_smul, h2 τ k hk v u hu]
  · rw [LinearMap.compr₂_apply, h3, hΔ]
end GlobalTheory.MovedWeights
