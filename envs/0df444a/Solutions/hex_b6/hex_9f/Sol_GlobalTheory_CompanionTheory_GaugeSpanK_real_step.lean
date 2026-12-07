-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpanK.real_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:03.505135+00:00
-- url     : https://prove2.me/submissions/a5fba397-183f-492c-ad2b-43a7505a7f04

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul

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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.GaugeSpanK
theorem _root_.solution (C A P Q : ℝ) (T d e N : ℕ) (hA : 0 < A) (hP : 0 < P) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (h : A ≤ Q * P ^ e) : C / A ^ T / P ^ (N + e * d) ≤ C * Q ^ d / A ^ (T + d) / P ^ N := by
  have h1 : A ^ d ≤ Q ^ d * P ^ (e * d) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hA.le h d
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ C * (A ^ T * P ^ N) := by positivity
  calc C * (A ^ (T + d) * P ^ N) = C * (A ^ T * P ^ N) * A ^ d := by ring
    _ ≤ C * (A ^ T * P ^ N) * (Q ^ d * P ^ (e * d)) := mul_le_mul_of_nonneg_left h1 h2
    _ = C * Q ^ d * (A ^ T * P ^ (N + e * d)) := by ring
end GlobalTheory.CompanionTheory.GaugeSpanK
