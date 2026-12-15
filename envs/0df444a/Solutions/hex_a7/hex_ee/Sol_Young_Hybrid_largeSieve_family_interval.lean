-- Prove2me | solution 1 for Young.Hybrid.largeSieve_family_interval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:29.253953+00:00
-- url     : https://prove2.me/submissions/e1830279-84a3-4bf8-be41-aca857a39731

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Theorems.hex_b4.hex_93.Thm_Young_Hybrid_largeSieve_family
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/



variable {Q k : ℕ}













/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/













/-! ### Integrating over `x` -/

















/-! ### The hybrid large sieve -/



end Young.Hybrid



open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

/-- The large sieve for the family, for coefficients supported in `[M, M + L)`. -/
theorem solution (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, M ≤ n ∧ n < M + L) (b : ℕ → ℂ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ s, b n * χ n * θ n‖ ^ 2) ≤
      (4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  classical
  set a : ℕ → ℂ := fun i ↦ if M + i ∈ s then b (M + i) else 0 with ha
  have hsub : s ⊆ (range L).image (M + ·) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hs n hn
    exact mem_image.2 ⟨n - M, mem_range.2 (by omega), by omega⟩
  have hinj : Set.InjOn (M + ·) (range L : Set ℕ) := fun i _ j _ h ↦ by simpa using h
  have reindexC : ∀ (f : ℕ → ℂ),
      ∑ n ∈ s, f n = ∑ i ∈ range L, if M + i ∈ s then f (M + i) else 0 := by
    intro f
    rw [← sum_image (f := fun n ↦ if n ∈ s then f n else 0) hinj, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
  have reindexR : ∀ (f : ℕ → ℝ),
      ∑ n ∈ s, f n = ∑ i ∈ range L, if M + i ∈ s then f (M + i) else 0 := by
    intro f
    rw [← sum_image (f := fun n ↦ if n ∈ s then f n else 0) hinj, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
  have h := largeSieve_family hQ hk (M : ℤ) L a
  have e1 : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ∑ i ∈ range L, a i * χ ((M + i : ℤ) : ZMod q) * θ ((M + i : ℤ) : ZMod k) =
        ∑ n ∈ s, b n * χ n * θ n := by
    intro q χ θ
    rw [reindexC (fun n ↦ b n * χ n * θ n)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ha]
    split_ifs <;> push_cast <;> simp
  have e2 : ∑ i ∈ range L, ‖a i‖ ^ 2 = ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [reindexR (fun n ↦ ‖b n‖ ^ 2)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ha]
    split_ifs <;> simp
  simp_rw [e1, e2] at h
  exact h
