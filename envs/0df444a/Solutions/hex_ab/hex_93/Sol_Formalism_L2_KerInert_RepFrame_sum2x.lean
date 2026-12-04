-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.sum2x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:45.732129+00:00
-- url     : https://prove2.me/submissions/177787ce-d6ec-4935-a9ae-303b189a2859

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_16.hex_6f.Thm_Formalism_L2_G_Pend_dualT
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi dualT)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution {R : Type} [CommRing R] {α β : Type} [Fintype α] [Fintype β] (x u : β → R) (y z : α → R) (w1 w2 : R) :
    ∑ B, ∑ A, (x B * y A * w1) * (z A * u B * w2) = (∑ A, y A * z A) * (∑ B, u B * x B) * (w1 * w2) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  ring
end Formalism.L2.KerInert.RepFrame
