-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.comm_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:07.918356+00:00
-- url     : https://prove2.me/submissions/1ba5f48f-21a4-4e01-9b5e-1682ff810937

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul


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
theorem _root_.solution (hB0 : B0) {v : Pl} {x : GL (Fin 2) (Qv v)} {h y : G2} (a : IsLoc2 v x h) (hy : finAt v y = 1) :
    y * h = h * y :=
  hB0.2.2.2.1 _ _ (fun v' => by
    rw [Reduction.finAt_mul, Reduction.finAt_mul]
    by_cases e : v' = v
    · subst e; rw [hy, one_mul, mul_one]
    · rw [a.2.1 v' e, one_mul, mul_one]) (fun w => by
    rw [Reduction.infAt_mul, Reduction.infAt_mul, a.2.2, one_mul, mul_one])
end GlobalTheory.CompanionTheory.RankinHecke
