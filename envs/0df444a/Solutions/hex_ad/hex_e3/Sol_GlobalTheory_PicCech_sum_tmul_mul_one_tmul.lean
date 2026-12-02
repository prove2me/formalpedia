-- Prove2me | solution 1 for GlobalTheory.PicCech.sum_tmul_mul_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:27:08.381024+00:00
-- url     : https://prove2.me/submissions/16f6cca6-4269-4356-b6b7-a1d11af41cbf

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_PicCech_tmul_eq_tmul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.PicCech
theorem _root_.solution {ι : Type} [Fintype ι] (x y : ι → B) (hs : ∑ i, x i * y i = 1) {b : B}
    (hb : ∀ i, y i * b ∈ (1 : Submodule A B)) :
    (∑ i, x i ⊗ₜ[A] y i) * ((1 : B) ⊗ₜ[A] b) = b ⊗ₜ[A] (1 : B) := by
  rw [Finset.sum_mul]
  simp_rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => tmul_eq_tmul_one (hb i) (x i)), ← TensorProduct.sum_tmul]
  congr 1
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hs, one_mul]
end GlobalTheory.PicCech
