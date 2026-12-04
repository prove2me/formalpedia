-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.prod_X_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:39:11.619298+00:00
-- url     : https://prove2.me/submissions/e5c0de31-2645-438c-b21d-835e85e45958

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution {m : ℕ} (κ : Fin m → D.what₂.Tau × Fin N' × Fin N) :
    (∏ j, X (κ j) : MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ) = monomial (ak D κ) 1 := by
  unfold ak
  rw [monomial_sum_one]
  rfl
end Formalism.L2.KerInert.PullbackComparison
