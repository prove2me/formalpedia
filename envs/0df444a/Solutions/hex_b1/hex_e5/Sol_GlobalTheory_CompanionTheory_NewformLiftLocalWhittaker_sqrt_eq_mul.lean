-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.sqrt_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:30.907223+00:00
-- url     : https://prove2.me/submissions/92ff9402-baee-4ffc-b1b5-2782da3410cf

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
theorem _root_.solution {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (h2 : r ^ 2 = p ^ (k - 1)) :
    Real.sqrt p = p ^ (1 - (k : ℝ) / 2) * r := by
  have e : r = p ^ (((k : ℝ) - 1) / 2) := by
    have h3 : r = (r ^ 2) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
    rw [h3, h2, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, Nat.cast_sub hk]
    congr 1
    push_cast
    ring
  rw [e, ← Real.rpow_add hp, Real.sqrt_eq_rpow]
  congr 1
  ring
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
