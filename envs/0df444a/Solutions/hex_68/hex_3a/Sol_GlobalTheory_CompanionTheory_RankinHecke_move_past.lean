-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.move_past
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:51.345386+00:00
-- url     : https://prove2.me/submissions/dd9d1b3b-f187-4272-b3d2-115b9f5da3d8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_60.hex_85.Thm_GlobalTheory_CompanionTheory_RankinHecke_comm_loc
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution (hB0 : B0) {v : Pl} {φ : G2 → ℂ} {y h : G2} {c₀ c₁ : ℂ} (hc₁ : c₁ ≠ 0) {x₀ : GL (Fin 2) (Qv v)}
    (hl : IsLoc2 v x₀ h) (hfa : finAt v y = x₀) (h0 : ∀ g, φ (g * y) = c₀ * φ g) (h1 : ∀ g, φ (g * h) = c₁ * φ g)
    {x : GL (Fin 2) (Qv v)} {t : G2} (ht : IsLoc2 v x t) (g : G2) : φ (g * y * t) = c₀ * c₁⁻¹ * φ (g * h * t) := by
  have hinv : ∀ g', φ (g' * h⁻¹) = c₁⁻¹ * φ g' := fun g' => by
    have := h1 (g' * h⁻¹)
    rw [inv_mul_cancel_right] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
  have hy' : finAt v (h⁻¹ * y) = 1 := by
    rw [Reduction.finAt_mul, Reduction.finAt_inv, hl.1, hfa, inv_mul_cancel]
  have hc := comm_loc hB0 ht hy'
  have e : g * y * t = g * h * t * (h⁻¹ * y) := by
    calc g * y * t = g * h * ((h⁻¹ * y) * t) := by group
      _ = g * h * (t * (h⁻¹ * y)) := by rw [hc]
      _ = _ := by group
  have e2 : ∀ g', φ (g' * (h⁻¹ * y)) = c₀ * c₁⁻¹ * φ g' := fun g' => by
    rw [← mul_assoc, h0, hinv, mul_assoc]
  rw [e]
  exact e2 _
end GlobalTheory.CompanionTheory.RankinHecke
