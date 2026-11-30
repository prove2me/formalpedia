-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_mulVec_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:58:00.58474+00:00
-- url     : https://prove2.me/submissions/b333a7c9-245a-47dd-ba7d-4bd33cc47e5c

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_HermEichler_eich_mulVec
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_HermEichler_hf_add_right
import Theorems.hex_91.hex_11.Thm_GlobalTheory_HermEichler_hf_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.HermEichler
theorem _root_.solution {x y : Fin n → R} {ι : Matrix (Fin n) (Fin m) R} (hyx : hf c J y x = 1)
    (hyι : ∀ z, hf c J y (ι *ᵥ z) = 0) (a : R) (v : Fin m → R) :
    eich c J x ι a v *ᵥ y = a • x + y + ι *ᵥ v := by
  rw [eich_mulVec, hf_add_right, hf_smul_right, hyx, hyι]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
end GlobalTheory.HermEichler
