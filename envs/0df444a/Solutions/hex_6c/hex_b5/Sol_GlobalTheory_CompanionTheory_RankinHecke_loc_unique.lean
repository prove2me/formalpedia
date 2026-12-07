-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.loc_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:25.010756+00:00
-- url     : https://prove2.me/submissions/6997a359-03c7-4eac-9763-1a93a764d436

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues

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
theorem _root_.solution (hB0 : B0) {v : Pl} {x : GL (Fin 2) (Qv v)} {h h' : G2} (a : IsLoc2 v x h) (b : IsLoc2 v x h') : h = h' :=
  hB0.2.2.2.1 h h' (fun v' => by
    by_cases e : v' = v
    · subst e; rw [a.1, b.1]
    · rw [a.2.1 v' e, b.2.1 v' e]) (fun w => by rw [a.2.2, b.2.2])
end GlobalTheory.CompanionTheory.RankinHecke
