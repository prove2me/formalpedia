-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.natCast_ne_zero_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:20.18536+00:00
-- url     : https://prove2.me/submissions/a4b49976-206b-4691-b7a2-3a8443aaa951

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
namespace GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
theorem _root_.solution (N : ℕ) [NeZero N] (v : Pl) : (N : Qv v) ≠ 0 := by
  have h : (algebraMap ℚ (Qv v)) (N : ℚ) ≠ 0 :=
    (map_ne_zero _).2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  rwa [map_natCast] at h
end GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
