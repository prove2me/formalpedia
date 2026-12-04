-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:27.379581+00:00
-- url     : https://prove2.me/submissions/6583513e-d9cd-4692-963e-fe5b12797ce8

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (φ : D.host.E →+* ℂ) (x : D.host.E) : φ x ∈ Qbar :=
  (IsIntegral.of_finite ℚ x).map φ.toRatAlgHom
end Formalism.L2.KerInert.PullbackComparison
