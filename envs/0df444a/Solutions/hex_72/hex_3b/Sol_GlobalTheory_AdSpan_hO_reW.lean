-- Prove2me | solution 1 for GlobalTheory.AdSpan.hO_reW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:22.517541+00:00
-- url     : https://prove2.me/submissions/00d2e859-04d3-4d42-b0f4-ec85ffe74c41

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceInverseGramConjSmulEq
import Theorems.hex_cf.hex_36.Thm_GlobalTheory_AdSpan_hO_eq_trace
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_AdSpan_trace_inverseGram_conj_smul_eq
import Theorems.hex_b9.hex_1f.Thm_GlobalTheory_AdSpan_gram_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan
variable {D : D7}
variable (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
namespace GlobalTheory.AdSpan
theorem _root_.solution (x y : WO (reS S b) T) : hO S T (reW S T b x) (reW S T b y) = hO (reS S b) T x y := by
  rw [hO_eq_trace, hO_eq_trace]
  exact trace_inverseGram_conj_smul_eq (cA D) _ _ _ _ x y (gram_key S b)
end GlobalTheory.AdSpan
