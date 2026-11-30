-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_re_Hf_add__cdb7d4626ea1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:14.788941+00:00
-- url     : https://prove2.me/submissions/69167ed3-00f0-4391-92c0-a48610eeb466

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_f0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_9c.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_re_swap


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
theorem _root_.solution (T : Tor D) (z x : VC D N N') :
    (Hf D T (z + x) (z + x)).re =
      (Hf D T z z).re + 2 * (Hf D T z x).re + (Hf D T x x).re := by
  rw [Hf_add_left, Hf_add_right, Hf_add_right, Complex.add_re, Complex.add_re, Complex.add_re,
    Hf_re_swap T z x]
  ring
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
