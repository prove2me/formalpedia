-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.all_coeff_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:57:59.819675+00:00
-- url     : https://prove2.me/submissions/22a20617-707c-439e-b19c-645c23d40206

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
import Theorems.hex_e0.hex_14.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_coeff_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
theorem _root_.solution (ℓ : O) (n k : ℕ) (p : PowerSeries O) (hp : (X - C ℓ) * p ∈ J ℓ n k)
    (htop : ℓ ^ k ∣ coeff (n - 1) p) : ∀ i < n, ℓ ^ k ∣ coeff i p := by

  have key : ∀ j i, i + j = n - 1 → i < n → ℓ ^ k ∣ coeff i p := by
    intro j
    induction j with
    | zero =>
      intro i hij _
      rw [show i = n - 1 by omega]
      exact htop
    | succ j ih =>
      intro i hij hi
      rw [Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_step ℓ p i]
      exact dvd_add (Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_dvd_of_mem ℓ n k hp (i + 1) (by omega))
        (dvd_mul_of_dvd_right (ih (i + 1) (by omega) (by omega)) _)
  intro i hi
  exact key (n - 1 - i) i (by omega) hi
end Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
