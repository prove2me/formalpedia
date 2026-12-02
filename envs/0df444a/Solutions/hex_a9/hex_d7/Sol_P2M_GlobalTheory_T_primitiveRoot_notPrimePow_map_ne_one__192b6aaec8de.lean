-- Prove2me | solution 1 for P2M_GlobalTheory_T_primitiveRoot_notPrimePow_map_ne_one__192b6aaec8de
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T22:55:49.588183+00:00
-- url     : https://prove2.me/submissions/97a54987-4c32-4cda-af70-a9d02ef9ff8e

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOne
import Definitions.hex_4c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOneStatement
import Mathlib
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
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (k : Type) [Field k] (O : Type) [CommRing O] [IsDomain O] (f : O →+* k) (ζ : O) (n : ℕ), 1 < n → IsPrimitiveRoot ζ n → (¬ IsPrimePow n) → f ζ ≠ 1  := by
  intro k _ O _ _ f ζ n hn hζ hnp hf
  have h1 : (Polynomial.cyclotomic n k).eval 1 = 1 := by
    apply Polynomial.eval_one_cyclotomic_not_prime_pow
    intro p hp m hm
    exact hnp ⟨p, m, hp.prime, Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega), hm⟩
  have h2 : (Polynomial.cyclotomic n O).eval ζ = 0 := hζ.isRoot_cyclotomic (by omega)
  have h3 : (Polynomial.cyclotomic n k).eval (f ζ) = 0 := by
    rw [← Polynomial.map_cyclotomic n f, Polynomial.eval_map, Polynomial.eval₂_at_apply, h2, map_zero]
  rw [hf, h1] at h3
  exact one_ne_zero h3



