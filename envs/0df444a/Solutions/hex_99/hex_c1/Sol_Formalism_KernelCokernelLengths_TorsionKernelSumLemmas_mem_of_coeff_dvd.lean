-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.mem_of_coeff_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:03:45.026504+00:00
-- url     : https://prove2.me/submissions/5b2f0887-3fd1-48b1-8d00-731ec90e5bc6

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum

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
theorem _root_.solution (ℓ : O) (n k : ℕ) (p : PowerSeries O)
    (hp : ∀ i < n, ℓ ^ k ∣ coeff i p) : p ∈ J ℓ n k := by
  have hp' : ∀ i < n, ∃ c, coeff i p = ℓ ^ k * c := fun i hi => hp i hi
  choose! c hc using hp'
  refine Ideal.mem_span_pair.mpr
    ⟨PowerSeries.mk fun j => coeff (j + n) p, PowerSeries.mk fun i => if i < n then c i else 0, ?_⟩
  ext i
  rw [map_add, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_mk]
  split_ifs with h1 h2 h2
  · omega
  · rw [Nat.sub_add_cancel h1]
    ring
  · rw [hc i h2]
    ring
  · omega
end Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
