-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftConductor.f0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:20.567068+00:00
-- url     : https://prove2.me/submissions/b94bfef8-2abd-421e-b141-9e097857b3c8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
import Theorems.hex_97.hex_5d.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_unram
import Theorems.hex_9f.hex_c5.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_value
import Theorems.hex_9c.hex_50.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_conductor_eq
import Theorems.hex_fd.hex_e6.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_sign_eq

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal)
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}
namespace GlobalTheory.CompanionTheory.NewformLiftConductor
theorem _root_.solution : Ad3.R.B0 → Ad3.R.F0b := by
  intro hB k N _ χ hχ hk ω hω
  obtain ⟨hloc, hinj, -⟩ := hB
  have hord : ∀ (v : Pl) (n : ℕ), n ≠ 0 → ord ((n : ℕ) : Qv v) = n.factorization (pOf v) :=
    fun v => (hloc v).2.2.2.2.1
  have hpr : ∀ v, (pOf v).Prime := fun v => (hloc v).2.2.1
  exact ⟨fun v hv => ⟨unram hω v hv, value hω hord hpr hinj v hv⟩,
    fun v hv => conductor_eq hω hχ hord hpr hinj v hv,
    fun S hS => sign_eq hω k hk S hS⟩
end GlobalTheory.CompanionTheory.NewformLiftConductor
