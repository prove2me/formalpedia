-- Prove2me | solution 1 for FourBlockIP.Lemma6.residue_class_convex_extensible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:58.188537+00:00
-- url     : https://prove2.me/submissions/b9fa9c46-3c60-4ff4-83ac-99006bd4ccc6

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT in
theorem solution {m n p M : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h1 : ∀ (r : Fin m → ℤ) (S : Submodule ℝ (Fin m → ℝ)),
      Module.finrank ℝ S ≤ p → ∀ fbar : SepConvexExt (n + m),
        EverywhereFinite (augment A) fbar →
        ConvexExtensibleOn (valueFn (augment A) fbar r M) {z | castVec z ∈ S})
    (C : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (r0 : Fin p → ℤ)
    (fbar : SepConvexExt (n + m)) (hfin : EverywhereFinite (augment A) fbar) :
    (∀ v : Fin p → ℤ,
      valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * r0 j) M
          (fun i => -∑ j, C i j * v j) =
        valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * (r0 j + (M : ℤ) * v j)) 0 0) ∧
    ConvexExtensibleOn (fun v : Fin p → ℤ =>
      valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * r0 j) M
        (fun i => -∑ j, C i j * v j)) Set.univ := by
  refine ⟨fun v => ?_, ?_⟩
  · unfold valueFn
    congr 1
    ext t
    simp only [Set.mem_setOf_eq]
    have e : ((fun i => b i - ∑ j, C i j * r0 j) + M • fun i => -∑ j, C i j * v j) =
        ((fun i => b i - ∑ j, C i j * (r0 j + (M : ℤ) * v j)) + (0 : ℕ) • (0 : Fin m → ℤ)) := by
      funext i
      rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply, smul_zero,
        add_zero, nsmul_eq_mul]
      have h2 : ∑ j, C i j * (r0 j + (M : ℤ) * v j) =
          ∑ j, C i j * r0 j + (M : ℤ) * ∑ j, C i j * v j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      ring
    rw [e]
  · let Cr : Matrix (Fin m) (Fin p) ℝ := C.map (Int.cast : ℤ → ℝ)
    let S : Submodule ℝ (Fin m → ℝ) := LinearMap.range (Matrix.mulVecLin Cr)
    have hS : Module.finrank ℝ S ≤ p := by
      have := LinearMap.finrank_range_le (Matrix.mulVecLin Cr)
      simpa using this
    obtain ⟨F, hbot, hconv, hagree⟩ := h1 (fun i => b i - ∑ j, C i j * r0 j) S hS fbar hfin
    let G : (Fin p → ℝ) → (Fin m → ℝ) := fun w i => -∑ j, (C i j : ℝ) * w j
    refine ⟨fun w => F (G w), fun w => hbot _, ?_, ?_⟩
    · intro x hx y hy a c ha hc hac
      have := hconv (x := (G x.1, x.2)) (y := (G y.1, y.2)) hx hy ha hc hac
      simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at this ⊢
      convert this using 2
      funext i
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [show ∑ j, (C i j : ℝ) * (a * x.1 j) = a * ∑ j, (C i j : ℝ) * x.1 j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring,
        show ∑ j, (C i j : ℝ) * (c * y.1 j) = c * ∑ j, (C i j : ℝ) * y.1 j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    · intro v _
      have hmem : (fun i => -∑ j, C i j * v j) ∈ {z : Fin m → ℤ | castVec z ∈ S} := by
        refine ⟨fun j => -(v j : ℝ), ?_⟩
        funext i
        simp [Cr, castVec, Matrix.mulVec, dotProduct]
      refine (congrArg F ?_).trans (hagree _ hmem)
      funext i
      simp [G, castVec]
