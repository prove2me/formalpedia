-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.pow_mul_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:36.285412+00:00
-- url     : https://prove2.me/submissions/62bbfc25-e36c-4f34-bad5-8621155e525f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 ≤ y → y ^ n * Real.exp (-c * y) ≤ K := by
  refine ⟨n.factorial / c ^ n, by positivity, fun y hy => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * y) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity), neg_mul, Real.exp_neg]
  have hE := Real.exp_pos (c * y)
  rw [mul_pow] at h
  calc y ^ n * (Real.exp (c * y))⁻¹ * c ^ n = (c ^ n * y ^ n) * (Real.exp (c * y))⁻¹ := by ring
    _ ≤ (Real.exp (c * y) * n.factorial) * (Real.exp (c * y))⁻¹ := by gcongr
    _ = n.factorial := by field_simp
end GlobalTheory.CompanionTheory.NewformLiftDecay
