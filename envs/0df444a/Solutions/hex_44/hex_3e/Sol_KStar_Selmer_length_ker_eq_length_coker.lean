-- Prove2me | solution 1 for KStar.Selmer.length_ker_eq_length_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:32.290081+00:00
-- url     : https://prove2.me/submissions/742ac32c-44e2-4dbd-83d8-40213aa1b1a0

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
theorem _root_.solution (f : A →ₗ[R] A) (hfin : Module.length R A ≠ ⊤) :
    Module.length R (LinearMap.ker f) = Module.length R (A ⧸ LinearMap.range f) := by
  have h1 := length_add_of_exact₄ (LinearMap.ker f).subtype f (LinearMap.range f).mkQ
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map f)
    (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
  rw [add_comm (Module.length R (LinearMap.ker f))] at h1
  exact ENat.add_right_injective_of_ne_top hfin h1
end KStar.Selmer
