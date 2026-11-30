-- Prove2me | solution 1 for GlobalTheory.SymNorm.conj_elemU_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:15:48.44606+00:00
-- url     : https://prove2.me/submissions/10a05e8c-c5e5-4c03-8d2b-677100fae1c8

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
import Theorems.hex_a6.hex_94.Thm_P2M_GlobalTheory_SymNorm_mul_single_mul__8dadf5cde76b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.SymNorm
theorem _root_.solution (M : GL (Fin n) k) (p q : Fin n) (hpq : p ≠ q) (s : k) (i j : Fin n) :
    ((M * elemU p q hpq s * M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j =
      (1 : Matrix (Fin n) (Fin n) k) i j +
        (M : Matrix (Fin n) (Fin n) k) i p * s * ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) q j := by
  have : ((M * elemU p q hpq s * M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      1 + (M : Matrix (Fin n) (Fin n) k) * single p q s * ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
    rw [Units.val_mul, Units.val_mul]
    show (M : Matrix (Fin n) (Fin n) k) * (1 + single p q s) * _ = _
    rw [mul_add, mul_one, add_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [this, Matrix.add_apply, mul_single_mul']
end GlobalTheory.SymNorm
