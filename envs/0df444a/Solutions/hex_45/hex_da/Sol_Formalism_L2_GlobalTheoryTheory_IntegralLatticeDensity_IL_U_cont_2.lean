-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.U_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:50.365177+00:00
-- url     : https://prove2.me/submissions/2ae2ec74-1b4b-444f-ab63-0cf0d3146557

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_b5.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_Hf_cont_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {G : VC D N N' → ℂ} (hG : Continuous G) (x : VC D N N') :
    Continuous (U D T x G) := by
  have h1 := Hf_cont_left T x
  unfold U; fun_prop
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
