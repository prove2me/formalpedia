-- Prove2me | solution 1 for GlobalTheory.LogDR.ChartStalk.smul_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:00.950482+00:00
-- url     : https://prove2.me/submissions/d1c778c1-5059-4a6d-a83d-f3e61b592fab

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFormsEqChartForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartStalk
variable {K : Type} [Field K]
namespace GlobalTheory.LogDR.ChartStalk
theorem _root_.solution (g : Kˣ) : (g : K) • dlog g = dK (g : K) := by
  rw [dlog, smul_smul, Units.mul_inv, one_smul]
end GlobalTheory.LogDR.ChartStalk
