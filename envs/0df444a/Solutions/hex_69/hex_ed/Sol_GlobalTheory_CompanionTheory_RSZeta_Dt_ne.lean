-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.Dt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:31.521879+00:00
-- url     : https://prove2.me/submissions/9c1b4c61-f355-4edd-a5fc-8619d1e4369a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_pos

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
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution (g : G2) : ((Dt g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Dt_pos g).ne'
end GlobalTheory.CompanionTheory.RSZeta
