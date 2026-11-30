-- Prove2me | solution 1 for P2M_GlobalTheory_HermEichler_eich_mulVec___60afe4c2f505
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:35.012551+00:00
-- url     : https://prove2.me/submissions/ed57c47d-7980-4ab9-b699-1e36cb6f5c36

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
theorem _root_.solution {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R} (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R)
    (v z : Fin m → R) : eich c J x ι a v *ᵥ (ι *ᵥ z) = ι *ᵥ z + (-hf c J (ι *ᵥ z) (ι *ᵥ v)) • x := by
  rw [eich_mulVec, hf_add_right, hf_smul_right, hιx]; simp [sub_eq_add_neg]
end GlobalTheory.HermEichler
