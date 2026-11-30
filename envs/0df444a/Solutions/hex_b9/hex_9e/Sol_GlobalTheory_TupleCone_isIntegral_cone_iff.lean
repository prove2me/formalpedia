-- Prove2me | solution 1 for GlobalTheory.TupleCone.isIntegral_cone_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:04:20.763308+00:00
-- url     : https://prove2.me/submissions/92193ffd-fb38-422e-ba85-0220dfb9a2b2

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_b8.hex_62.Thm_GlobalTheory_TupleCone_mem_piece
import Theorems.hex_18.hex_e7.Thm_GlobalTheory_TupleCone_C_mul_X_mem_cone
import Theorems.hex_b5.hex_a2.Thm_GlobalTheory_TupleCone_coeff_spread

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
namespace GlobalTheory.TupleCone
theorem _root_.solution {p : L[X]} :
    IsIntegral (cone o t) p ↔ ∀ n, p.coeff n ∈ piece o t n := by
  constructor
  · intro hp n
    have h1 : ∀ s : cone o t, spread L s ∈ (mapRingHom (algebraMap (cone o t) L[X])).range := by
      rintro ⟨s, hs⟩
      induction hs using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        refine ⟨C ⟨_, C_mul_X_mem_cone s⟩ * X, ?_⟩
        simp [spread, mul_assoc]
      | algebraMap r =>
        refine ⟨C (algebraMap o _ r), ?_⟩
        simp [spread]
      | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
      | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy
    choose φ hφ using h1
    have hinj : Function.Injective (mapRingHom (algebraMap (cone o t) L[X])) :=
      Polynomial.map_injective _ Subtype.val_injective
    let ψ : cone o t →+* (cone o t)[X] :=
      { toFun := φ
        map_one' := hinj (by rw [hφ, map_one]; exact map_one _)
        map_zero' := hinj (by rw [hφ, map_zero]; exact map_zero _)
        map_add' := fun a b => hinj (by rw [map_add, hφ, hφ, hφ]; exact map_add _ _ _)
        map_mul' := fun a b => hinj (by rw [map_mul, hφ, hφ, hφ]; exact map_mul _ _ _) }
    letI : Algebra (cone o t)[X] L[X][X] := Polynomial.algebra _ _
    have h2 : IsIntegral (cone o t)[X] (spread L p) :=
      hp.map_of_comp_eq ψ (spread L) (RingHom.ext fun s => hφ s)
    rw [mem_piece, ← coeff_spread]
    exact Polynomial.isIntegral_iff_isIntegral_coeff.mp h2 n
  · intro h
    rw [p.as_sum_support_C_mul_X_pow]
    exact IsIntegral.sum _ fun n _ => h n
end GlobalTheory.TupleCone
