-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:19:37.411324+00:00
-- url     : https://prove2.me/submissions/bac1a5e2-cec1-4fe1-95a8-f205b43d3e9a

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_HermEichler_eich_mulVec
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_HermEichler_hf_add_left
import Theorems.hex_95.hex_31.Thm_GlobalTheory_HermEichler_hf_smul_left
import Theorems.hex_ae.hex_95.Thm_GlobalTheory_HermEichler_hf_sub_left
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_HermEichler_hf_add_right
import Theorems.hex_91.hex_11.Thm_GlobalTheory_HermEichler_hf_smul_right
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_HermEichler_hf_sub_right
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_HermEichler_hf_herm
import Theorems.hex_77.hex_ba.Thm_GlobalTheory_HermEichler_hf_single
import Theorems.hex_01.hex_3b.Thm_GlobalTheory_HermEichler_hf_mulVec_mulVec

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
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
variable {c J}
namespace GlobalTheory.HermEichler
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}
    (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) {a : R} {v : Fin m → R}
    (ha : a + c a + hf c J (ι *ᵥ v) (ι *ᵥ v) = 0) :
    (eich c J x ι a v)ᵀ * J * (eich c J x ι a v).map c = J := by
  have hxι : ∀ z, hf c J x (ι *ᵥ z) = 0 := fun z => by rw [hf_herm c J hc hJ, hιx, map_zero]
  refine Matrix.ext fun i j => ?_
  rw [← hf_single c ((eich c J x ι a v)ᵀ * J * (eich c J x ι a v).map c) i j, ← hf_mulVec_mulVec, ← hf_single c J i j]
  generalize (Pi.single i (1 : R) : Fin n → R) = s
  generalize (Pi.single j (1 : R) : Fin n → R) = t
  have h1 : hf c J x t = c (hf c J t x) := hf_herm c J hc hJ t x
  have h2 : hf c J (ι *ᵥ v) t = c (hf c J t (ι *ᵥ v)) := hf_herm c J hc hJ t _
  simp only [eich_mulVec, hf_add_left, hf_sub_left, hf_smul_left, hf_add_right, hf_sub_right, hf_smul_right, hxx, hιx, hxι,
    h1, h2, map_add, map_sub, map_mul, hc]
  linear_combination (hf c J s x * c (hf c J t x)) * ha
end GlobalTheory.HermEichler
