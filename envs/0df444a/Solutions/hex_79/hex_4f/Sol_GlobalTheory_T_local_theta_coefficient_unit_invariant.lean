-- Prove2me | solution 1 for GlobalTheory.T.local_theta_coefficient_unit_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:21.065797+00:00
-- url     : https://prove2.me/submissions/46b61e3a-af96-4154-aa4f-18b07e959925

import Mathlib
import Definitions.hex_73.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCoefficientUnitInvariant
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_88.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCoefficientUnitInvariantStatement
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_CompanionTheory_FexTheta_fL_mul_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → (¬ L.IsSp ∨ (Unr c v ∧ L.std)) → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K) (x : (Qv v)ˣ),
    ∀ e ∈ unQ v, fL L g ξ (x * e) = fL L g ξ x := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.fL_mul_unit | exact GlobalTheory.CompanionTheory.FexTheta.fL_mul_unit | (intros; apply GlobalTheory.CompanionTheory.FexTheta.fL_mul_unit <;> assumption)
end _root_.GlobalTheory.T
