-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSecPf.rsec_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:20:11.863301+00:00
-- url     : https://prove2.me/submissions/9b6e676c-3854-4ac5-a12c-7eb13f6eb038

import Mathlib
import Definitions.hex_10.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
import Definitions.hex_ca.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBoundStatement
import Definitions.hex_00.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
import Definitions.hex_d3.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbitStatement
import Definitions.hex_7c.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnDifferentiableOnIntegralStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnitStatement
import Definitions.hex_f4.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftCommutesLeviEmbeddingStatement
import Definitions.hex_29.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivarianceStatement
import Definitions.hex_b8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftUnipotentLeviCommutatorStatement
import Definitions.hex_64.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvarianceStatement
import Definitions.hex_93.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterQuadraticTraceStatement
import Definitions.hex_e7.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactorStatement
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Theorems.hex_65.hex_1e.Thm_GlobalTheory_CompanionTheory_RSecPf_rsec_levi
import Theorems.hex_7d.hex_ce.Thm_GlobalTheory_CompanionTheory_RSecPf_rsec_unip
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_26.Thm_GlobalTheory_T_parabolic_unipotent_levi_factor
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSecPf
variable {D : D7} {n ρ p : ℕ}
variable {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p) {ψ : AddChar (AF D.host.F) ℂ} (b₀ : HermE D ρ)
namespace GlobalTheory.CompanionTheory.RSecPf
theorem _root_.solution (hψ : IsCharAF D.host.F ψ) {χ χ' : (AE D)ˣ →* Circle} {θ : InfFam D} {Ω : G D p → Mx D ρ p → ℂ}
    (hΩ : IsTh ψ χ' θ b₀ m.μ Ω) {z : ℂ} {f : G D n → ℂ} (hf : IsLaw χ z f) (g : G D n) :
    IsLaw (χ * χ'⁻¹) z (Rsec M m ψ b₀ f g Ω) := by
  intro q hq a ha h
  obtain ⟨g₁, g₂, b, rfl, h1, h2⟩ := GlobalTheory.T.parabolic_unipotent_levi_factor D p q hq a ha
  rw [mul_assoc, rsec_unip M m b₀ hψ hΩ hf g g₁ b h1, rsec_levi M m b₀ hΩ hf g g₂ a h2]
end GlobalTheory.CompanionTheory.RSecPf
