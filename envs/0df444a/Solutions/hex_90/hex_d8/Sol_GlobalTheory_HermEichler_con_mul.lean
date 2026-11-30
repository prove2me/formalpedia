-- Prove2me | solution 1 for GlobalTheory.HermEichler.con_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:58.157348+00:00
-- url     : https://prove2.me/submissions/bf97eacf-8689-49a9-b941-c6529d22e89d

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_HermEichler_hf_add_left
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_HermEichler_hf_add_right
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
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {ι : Matrix (Fin n) (Fin m) R} {a₁ a₂ : R}
    {v₁ v₂ : Fin m → R} (h₁ : a₁ + c a₁ + hf c J (ι *ᵥ v₁) (ι *ᵥ v₁) = 0)
    (h₂ : a₂ + c a₂ + hf c J (ι *ᵥ v₂) (ι *ᵥ v₂) = 0) :
    (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) + c (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) +
      hf c J (ι *ᵥ (v₁ + v₂)) (ι *ᵥ (v₁ + v₂)) = 0 := by
  have h := hf_herm c J hc hJ (ι *ᵥ v₂) (ι *ᵥ v₁)
  simp only [Matrix.mulVec_add, hf_add_left, hf_add_right, map_add, map_sub]
  rw [← h]
  linear_combination h₁ + h₂
end GlobalTheory.HermEichler
