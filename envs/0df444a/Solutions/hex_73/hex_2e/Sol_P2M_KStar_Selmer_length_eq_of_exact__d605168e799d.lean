-- Prove2me | solution 1 for P2M_KStar_Selmer_length_eq_of_exact__d605168e799d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:08.605863+00:00
-- url     : https://prove2.me/submissions/b616a3ed-fbe8-4380-b89e-9d8262b56510

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact
import Theorems.hex_ca.hex_68.Thm_P2M_KStar_Selmer_length_add_of_exact__a604a417fade

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
namespace KStar.Selmer
theorem _root_.solution (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) (hAD : Module.length R A = Module.length R D)
    (hfin : Module.length R A ≠ ⊤) : Module.length R B = Module.length R C := by
  have h1 := length_add_of_exact₄ f g h hf hfg hgh hh
  rw [← hAD, add_comm (Module.length R B)] at h1
  exact (ENat.add_right_injective_of_ne_top hfin h1).symm
end KStar.Selmer
