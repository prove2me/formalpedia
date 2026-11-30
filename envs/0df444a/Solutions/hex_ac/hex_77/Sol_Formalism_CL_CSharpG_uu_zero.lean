-- Prove2me | solution 1 for Formalism.CL.CSharpG.uu_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:50:30.869912+00:00
-- url     : https://prove2.me/submissions/51380d89-9de1-41f1-82c1-f79590a70bfe

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution : uu p 0 = C ((p : ℚ_[p])⁻¹) * X ^ 1 := by
  simp [uu, phiIter, PowerSeries.smul_eq_C_mul, Polynomial.coe_X]
end Formalism.CL.CSharpG
