-- Prove2me | solution 1 for Young.Hybrid.changeLevel_apply_coprime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:58.511893+00:00
-- url     : https://prove2.me/submissions/3cdd42f5-fcfe-4792-86ca-a32a59c85150

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The characters of a decomposed pair (Theorem 1.5, stage C: (4.17), (4.24))

After Lemma 4.11 a pair of characters is `χᵢ = χᵢ' ζᵢ (γ ψᵢ)` (moduli `aᵢ`, `Pᵢ`, `R`) and
`θᵢ = δ θᵢ'`. The averaging characters `γ`, `δ` cancel in `\bar{χ₁θ₁} χ₂θ₂`:

* `conj_mul_decomp`: `\bar{χ₁θ₁}(n) χ₂θ₂(n) = \bar{Φ₁(n)} Φ₂(n) 1[(n, Rk) = 1]`, with the side
  values `Φᵢ(n) = χᵢ'(n) ζᵢ(n) ψᵢ(n) θᵢ'(n)` (`sideVal`), each depending on one side only.
* `isPrimitive_of_prodChar_left/right`: the CRT components of a primitive character are
  primitive.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

























section outerZeta

variable (q₁ q₂ : ℕ)



















end outerZeta

end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter ℂ n) {a : ℕ}
    (ha : Nat.Coprime a m) : changeLevel hm ψ a = ψ a := by
  have hc : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ha
  have := changeLevel_eq_cast_of_dvd' ψ hm hc
  simpa using this
