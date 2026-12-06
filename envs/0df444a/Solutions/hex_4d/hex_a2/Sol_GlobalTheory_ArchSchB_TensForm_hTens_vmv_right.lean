-- Prove2me | solution 1 for GlobalTheory.ArchSchB.TensForm.hTens_vmv_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:29:20.220983+00:00
-- url     : https://prove2.me/submissions/4aaa5a9f-7bff-4d99-a945-fb4f0a637608

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open GlobalTheory.WeilM
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.TensForm
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α] [Fintype β]
  (JA : Matrix α α A) (JB : Matrix β β A)
namespace GlobalTheory.ArchSchB.TensForm
theorem _root_.solution (x : Matrix α β A) (u : α → A) (a : β → A) :
    hTens c JA JB x (Matrix.vecMulVec u a) =
      ∑ i, ∑ j, x i j * (∑ k, JA i k * c (u k)) * (∑ l, JB j l * c (a l)) := by
  unfold hTens
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.vecMulVec_apply, map_mul]
  ring
end GlobalTheory.ArchSchB.TensForm
