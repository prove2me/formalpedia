-- Prove2me | solution 1 for N4Code.W3Sum_eq_W3primeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:19.981295+00:00
-- url     : https://prove2.me/submissions/d787a34b-6538-4372-832a-d1fa951f269e

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_6e.hex_a7.Thm_N4Code_w5Arg_reflect
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff
import Theorems.hex_29.hex_6b.Thm_N4Code_W3mem_reflect_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (h35 : count C 3 ≤ count C 5) :
    W3Sum C d = W3primeSumWide C d := by
  have hsub_even : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 hpar36.symm
  rcases hsub_even with ⟨rr, hrr⟩
  have hrr2 : count C 6 - count C 3 = 2 * rr := by omega
  have hdiv : (count C 6 - count C 3) / 2 = rr := by
    rw [hrr2, Nat.mul_div_right rr (by decide : 0 < 2)]
  have havg : (count C 3 + count C 6) / 2 = count C 3 + rr := by
    have hpar_sum : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
    rcases hpar_sum with ⟨kk, hkk⟩
    have hkk2 : count C 3 + count C 6 = 2 * kk := by omega
    have hrel : kk = count C 3 + rr := by omega
    rw [hkk2, Nat.mul_div_right kk (by decide : 0 < 2), hrel]
  let P : Finset (ℕ × ℕ) := (Finset.Icc 0 (count C 3)) ×ˢ (Finset.Icc 0 (count C 6))
  let Q : Finset (ℕ × ℕ) := (Finset.Icc 0 ((count C 3 + count C 6) / 2)) ×ˢ
    (Finset.Icc 0 ((count C 3 + count C 6) / 2))
  let s : Finset (ℕ × ℕ) := P.filter (fun p => W3mem C d p.1 p.2)
  let t : Finset (ℕ × ℕ) := Q.filter (fun p => W3primeMem C d p.1 p.2)
  let B : ℕ × ℕ → ℕ := fun p => Nat.choose (count C 3) p.1 *
    Nat.choose (count C 5) (w5ArgY3 C p.1) * Nat.choose (count C 6) p.2
  let B' : ℕ × ℕ → ℕ := fun p => Nat.choose (count C 3) (p.2 - rr) *
    Nat.choose (count C 5) (w5Arg C p.2) * Nat.choose (count C 6) (rr + p.1)
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 - rr, p.1 + rr)
  have hW3Sum : W3Sum C d = ∑ p ∈ s, B p := by
    unfold W3Sum s P B
    simp [Finset.sum_product, Finset.sum_filter]
  have hW3primeSum : W3primeSumWide C d = ∑ p ∈ t, B' p := by
    unfold W3primeSumWide t Q B'
    simp [Finset.sum_product, Finset.sum_filter, hdiv]
  have hbij : (∑ p ∈ s, B p) = ∑ p ∈ t, B' p := by
    refine Finset.sum_bij (fun p _ => φ p) ?hi ?inj ?surj ?h
    · intro p hp
      have hpW : W3mem C d p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hmemP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hw3le : p.1 ≤ count C 3 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP).1).2
      have hw6le : p.2 ≤ count C 6 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP).2).2
      have href := (W3mem_reflect_iff C d p.1 p.2 hpar36 h36).1 hpW
      dsimp [φ, t, Q]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [havg]
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp [Finset.mem_Icc]
          omega
        · simp [Finset.mem_Icc]
          omega
      · simpa [hdiv] using href
    · intro p₁ hp₁ p₂ hp₂ h
      dsimp [φ] at h
      have hcomp := Prod.ext_iff.mp h
      have hmemP₁ : p₁ ∈ P := (Finset.mem_filter.mp hp₁).1
      have hmemP₂ : p₂ ∈ P := (Finset.mem_filter.mp hp₂).1
      have hw6₁ : p₁.2 ≤ count C 6 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP₁).2).2
      have hw6₂ : p₂.2 ≤ count C 6 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP₂).2).2
      have hrr₁ : rr ≤ p₁.2 := by
        have hpW₁ : W3mem C d p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        omega
      have hrr₂ : rr ≤ p₂.2 := by
        have hpW₂ : W3mem C d p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        omega
      have h1 : p₁.2 = p₂.2 := by omega
      have h2 : p₁.1 = p₂.1 := by omega
      exact Prod.ext h2 h1
    · intro q hq
      have hqW : W3primeMem C d q.1 q.2 := (Finset.mem_filter.mp hq).2
      have hmemQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have hq1le : q.1 ≤ count C 3 + rr := by
        have h := (Finset.mem_product.mp hmemQ).1
        have h' : q.1 ≤ (count C 3 + count C 6) / 2 := (Finset.mem_Icc.mp h).2
        rw [havg] at h'
        exact h'
      have hq2le : q.2 ≤ count C 3 + rr := by
        have h := (Finset.mem_product.mp hmemQ).2
        have h' : q.2 ≤ (count C 3 + count C 6) / 2 := (Finset.mem_Icc.mp h).2
        rw [havg] at h'
        exact h'
      have hq2ge : rr ≤ q.2 := by
        have hbox : count C 6 ≤ 2 * q.2 + count C 3 := hqW.2.2.2.2.2.1
        omega
      have h6eq : count C 6 = count C 3 + 2 * rr := by omega
      let p : ℕ × ℕ := φ q
      refine ⟨p, ?_, ?_⟩
      · dsimp [p, s, P]
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · dsimp [φ]
            simp [Finset.mem_Icc]
            omega
          · dsimp [φ]
            simp [Finset.mem_Icc]
            omega
        · apply (W3mem_reflect_iff C d (q.2 - rr) (q.1 + rr) hpar36 h36).2
          rw [hdiv]
          have h1 : (q.1 + rr) - rr = q.1 := by omega
          have h2 : (q.2 - rr) + rr = q.2 := by omega
          rw [h1, h2]
          exact hqW
      · dsimp [p, φ]
        ext <;> omega
    · intro p hp
      have hpW : W3mem C d p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hmemP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hw3le : p.1 ≤ count C 3 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP).1).2
      have hw6le : p.2 ≤ count C 6 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmemP).2).2
      rcases hpW with ⟨hsum, hdiff, _hth, _hw3, _hw6⟩
      have hrle : rr ≤ p.2 := by omega
      dsimp [B, B', φ]
      have h5 := w5Arg_reflect C p.1 hpar35 hpar53 h35 h36
      dsimp [w5ArgY3] at h5
      rw [hdiv] at h5
      rw [h5]
      congr 1
      · congr 2
        omega
      · congr 2
        omega
  rw [hW3Sum, hW3primeSum]
  exact hbij
end N4Code
