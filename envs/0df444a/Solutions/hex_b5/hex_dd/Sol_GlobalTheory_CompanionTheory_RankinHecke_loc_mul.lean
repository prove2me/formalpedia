-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.loc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:42.474573+00:00
-- url     : https://prove2.me/submissions/9d0c87d5-1ed1-4c07-9a04-434141253954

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
theorem _root_.solution {v : Pl} {x x' : GL (Fin 2) (Qv v)} {h h' : G2} (a : IsLoc2 v x h) (b : IsLoc2 v x' h') :
    IsLoc2 v (x * x') (h * h') :=
  ⟨by rw [Reduction.finAt_mul, a.1, b.1], fun v' hv => by rw [Reduction.finAt_mul, a.2.1 v' hv, b.2.1 v' hv, one_mul],
    fun w => by rw [Reduction.infAt_mul, a.2.2, b.2.2, one_mul]⟩
end GlobalTheory.CompanionTheory.RankinHecke
