-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEigen.loc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:47.564377+00:00
-- url     : https://prove2.me/submissions/a796c21f-394d-4520-9266-142b7120a2bb

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSEigen
theorem _root_.solution {v : Pl} {x y : GL (Fin 2) (Qv v)} {h h' : G2} (hx : IsLoc2 v x h) (hy : IsLoc2 v y h') :
    IsLoc2 v (x * y) (h * h') :=
  ⟨by rw [GroundTheory.Automorphic.Reduction.finAt_mul, hx.1, hy.1],
   fun v' hv => by rw [GroundTheory.Automorphic.Reduction.finAt_mul, hx.2.1 v' hv, hy.2.1 v' hv, one_mul],
   fun w => by rw [GroundTheory.Automorphic.Reduction.infAt_mul, hx.2.2 w, hy.2.2 w, one_mul]⟩
end GlobalTheory.CompanionTheory.RSEigen
