-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.Ed_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:18.836901+00:00
-- url     : https://prove2.me/submissions/4cb1c6ec-fe9a-45bc-9dca-132ddd5c14f5

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_67.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegralStatement
import Definitions.hex_45.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableBoundaryZetaTermStatement
import Definitions.hex_a7.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrandStatement
import Definitions.hex_56.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerZetaIntegralBoundaryRelationStatement
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquationStatement
import Definitions.hex_0d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralFunctionalEquationStatement
import Definitions.hex_40.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralConvergence
import Theorems.hex_fe.hex_26.Thm_GlobalTheory_CompanionTheory_RSZeta_two_cpow_ne_one
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution {μ : Measure G2} {𝓕 : Set G2} {H : G2 → ℂ} {c : HeckeCharacter ℚ} {Φ Φ' : (Fin 2 → 𝔸[ℚ]) → ℂ}
    (h1 : Differentiable ℂ (Zp μ 𝓕 H c Φ)) (h2 : Differentiable ℂ (Zp μ 𝓕 H c⁻¹ Φ'))
    (h3 : Differentiable ℂ (Bd μ 𝓕 H c)) : DifferentiableOn ℂ (Ed μ 𝓕 H c Φ Φ') {s | 0 < s.re} := by
  have hp : ∀ f : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ fun s => (2 : ℂ) ^ f s := fun f hf s =>
    (hf s).const_cpow (Or.inl (by norm_num))
  have e1 : Differentiable ℂ fun s : ℂ => (2 : ℂ) ^ (1 - s) := hp _ (by fun_prop)
  have e2 : Differentiable ℂ fun s : ℂ => (2 : ℂ) ^ (-s) := hp _ (by fun_prop)
  have e3 : Differentiable ℂ fun s : ℂ => Zp μ 𝓕 H c⁻¹ Φ' (1 - s) := h2.comp (by fun_prop)
  have e4 : Differentiable ℂ fun s : ℂ => Bd μ 𝓕 H c (s - 1) := h3.comp (by fun_prop)
  have e5 : DifferentiableOn ℂ (Jh μ 𝓕 H c) {s | 0 < s.re} := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((h3 s).mul (e2 s)).div ((differentiableAt_const _).sub (e2 s)) (two_cpow_ne_one hs)
  unfold Ed
  exact (((differentiable_const _).sub e1).differentiableOn.mul
    ((h1.add e3).differentiableOn.sub ((differentiable_const _).differentiableOn.mul e5))).add
    (((differentiable_const _).mul e1).mul e4).differentiableOn
end GlobalTheory.CompanionTheory.RSZeta
