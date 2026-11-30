-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.ep_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:35.275377+00:00
-- url     : https://prove2.me/submissions/f932be4e-a50f-42a7-b18d-340d91f5a7e8

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_83.hex_a6.Thm_UpperTheory_Reformulated_B_Qj15_ep_eq_one_iff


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
theorem _root_.solution (t : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = 1 ↔ ∃ n : ℤ, t = n := by
  first | exact UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff .. | (apply UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff <;> assumption) | (apply @UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff <;> assumption) | (apply @UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.Qj15.ep_eq_one_iff t
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
