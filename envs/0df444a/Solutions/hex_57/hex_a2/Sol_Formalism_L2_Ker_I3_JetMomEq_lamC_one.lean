-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.lamC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:54.671424+00:00
-- url     : https://prove2.me/submissions/bf75fbb2-9e99-4020-af38-cfc1f9caeacf

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {q : ℕ} [Fact q.Prime]
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (lam : Qbar →+* ℂ_[q]) : lamC lam 1 = 1 := by
  unfold lamC
  rw [dif_pos (one_mem _)]
  exact map_one lam
end Formalism.L2.Ker.I3.JetMomEq
