-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.Hf_im_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:52:58.609412+00:00
-- url     : https://prove2.me/submissions/20480d6e-52ad-4800-b52d-74890019cde3

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_27.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_herm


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
theorem _root_.solution (T : Tor D) (x y : VC D N N') : (Hf D T y x).im = -(Hf D T x y).im := by
  rw [Hf_herm T x y, Complex.conj_im]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
