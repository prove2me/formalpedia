-- Prove2me | solution 1 for GlobalTheory.T.flat_tensor_kernel_mem_map_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:46.36504+00:00
-- url     : https://prove2.me/submissions/065bfe3a-fc00-4567-b558-d9e3ebcb8cbc

import Mathlib
import Definitions.hex_9c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleModelDegree
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_5b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorKernelMemMapIdeal
import Theorems.hex_3c.hex_96.Thm_GlobalTheory_flat_one_tmul_eq_zero_mem_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P T L : Type) [CommRing P] [CommRing T] [CommRing L] [Algebra P T] [Algebra P L] [Module.Flat P L] (I : Ideal P),
    RingHom.ker (algebraMap P T) = I → ∀ y : L, (1 : T) ⊗ₜ[P] y = 0 → y ∈ I.map (algebraMap P L) := by
  first | (exact @GlobalTheory.flat_one_tmul_eq_zero_mem_map) | (exact GlobalTheory.flat_one_tmul_eq_zero_mem_map) | (intros; apply GlobalTheory.flat_one_tmul_eq_zero_mem_map  <;> assumption)
end _root_.GlobalTheory.T
