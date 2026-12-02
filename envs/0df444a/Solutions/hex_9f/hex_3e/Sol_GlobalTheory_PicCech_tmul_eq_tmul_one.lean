-- Prove2me | solution 1 for GlobalTheory.PicCech.tmul_eq_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:25:41.104626+00:00
-- url     : https://prove2.me/submissions/caa7882a-acc2-4eb2-882e-d247a68392c1

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq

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
theorem _root_.solution {c : B} (hc : c ∈ (1 : Submodule A B)) (p : B) :
    p ⊗ₜ[A] c = (p * c) ⊗ₜ[A] (1 : B) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hc
  rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
end GlobalTheory.PicCech
