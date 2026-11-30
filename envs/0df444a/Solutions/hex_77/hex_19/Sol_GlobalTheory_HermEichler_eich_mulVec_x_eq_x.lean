-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_mulVec_x_eq_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:10.811921+00:00
-- url     : https://prove2.me/submissions/e0fce786-a69d-4924-93b9-030bbea9a49e

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_HermEichler_eich_mulVec
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_HermEichler_hf_add_right
import Theorems.hex_91.hex_11.Thm_GlobalTheory_HermEichler_hf_smul_right
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_HermEichler_hf_herm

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
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R}
    {ι : Matrix (Fin n) (Fin m) R} (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R) (v : Fin m → R) :
    eich c J x ι a v *ᵥ x = x := by
  have hxι : ∀ z, hf c J x (ι *ᵥ z) = 0 := fun z => by rw [hf_herm c J hc hJ, hιx, map_zero]
  rw [eich_mulVec, hf_add_right, hf_smul_right, hxx, hxι]; simp
end GlobalTheory.HermEichler
