-- Prove2me | solution 1 for GlobalTheory.primitiveRoot_notPrimePow_map_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:41:43.08941+00:00
-- url     : https://prove2.me/submissions/5dce0d6c-a440-442a-93fe-725d8baa427e

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOne
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
open GlobalTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] (O : Type) [CommRing O] [IsDomain O] (f : O →+* k) (ζ : O) (n : ℕ),
      1 < n → IsPrimitiveRoot ζ n → (¬ IsPrimePow n) → f ζ ≠ 1  := by
  intro k _ O _ _ f ζ n hn hζ hpp h1
  have h0 : (Polynomial.cyclotomic n O).IsRoot ζ := hζ.isRoot_cyclotomic (by omega)
  have h2 : (Polynomial.cyclotomic n k).eval (1 : k) = 0 := by
    have := h0.map (f := f)
    rw [Polynomial.map_cyclotomic, h1] at this
    exact this
  have h3 : (Polynomial.cyclotomic n ℤ).eval (1 : ℤ) = 1 := by
    refine Polynomial.eval_one_cyclotomic_not_prime_pow (fun {p} hp m hm => ?_)
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, pow_zero] at hm; omega
    · exact hpp ⟨p, m, hp.prime, h, hm⟩
  have h4 : (Polynomial.cyclotomic n k).eval (1 : k) = 1 := by
    rw [← Polynomial.map_cyclotomic n (Int.castRingHom k), Polynomial.eval_map, ← map_one (Int.castRingHom k),
      Polynomial.eval₂_at_apply, h3, map_one]
  rw [h4] at h2
  exact one_ne_zero h2

