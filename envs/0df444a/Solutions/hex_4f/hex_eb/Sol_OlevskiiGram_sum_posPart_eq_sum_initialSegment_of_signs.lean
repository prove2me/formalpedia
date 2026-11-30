-- Prove2me | solution 1 for OlevskiiGram.sum_posPart_eq_sum_initialSegment_of_signs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:12:55.310804+00:00
-- url     : https://prove2.me/submissions/a8fc5023-33e0-4c23-8395-31a7bf9f7b43

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N m : ℕ} (hN : m + 1 ≤ N) (lam : Fin N → ℝ)
    (hpos : ∀ r : Fin (m + 1), 0 ≤ lam (Fin.castLE hN r))
    (hnonpos : ∀ i : Fin N, m + 1 ≤ (i : ℕ) → lam i ≤ 0) :
    (∑ i : Fin N, (lam i)⁺) =
      ∑ r : Fin (m + 1), lam (Fin.castLE hN r) := by
  let f : ℕ → ℝ := fun k => if hk : k < N then (lam ⟨k, hk⟩)⁺ else 0
  let g : ℕ → ℝ := fun k => if hk : k < N then lam ⟨k, hk⟩ else 0
  have htotal_fin_to_range :
      (∑ i : Fin N, (lam i)⁺) = ∑ k ∈ Finset.range N, f k := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _hi
    simp [f]
  have hinitial_fin_to_range :
      (∑ r : Fin (m + 1), lam (Fin.castLE hN r)) =
        ∑ k ∈ Finset.range (m + 1), g k := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _hi
    have hltN : (i : ℕ) < N := lt_of_lt_of_le i.isLt hN
    simp [g, hltN, Fin.castLE]
  rw [htotal_fin_to_range, hinitial_fin_to_range]
  have hsplit := Finset.sum_range_add f (m + 1) (N - (m + 1))
  have hNadd : m + 1 + (N - (m + 1)) = N := Nat.add_sub_of_le hN
  rw [hNadd] at hsplit
  rw [hsplit]
  have hfirst :
      ∑ x ∈ Finset.range (m + 1), f x =
        ∑ x ∈ Finset.range (m + 1), g x := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkltm : k < m + 1 := Finset.mem_range.mp hk
    have hkltN : k < N := lt_of_lt_of_le hkltm hN
    have hrpos := hpos ⟨k, hkltm⟩
    have hrpos' : 0 ≤ lam ⟨k, hkltN⟩ := by
      simpa [Fin.castLE] using hrpos
    simp [f, g, hkltN, posPart_eq_self.mpr hrpos']
  have htail : ∑ x ∈ Finset.range (N - (m + 1)), f (m + 1 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxlt : x < N - (m + 1) := Finset.mem_range.mp hx
    have hkltN : m + 1 + x < N := by omega
    have hnon := hnonpos ⟨m + 1 + x, hkltN⟩ (by simp)
    simp [f, hkltN, posPart_eq_zero.mpr hnon]
  rw [hfirst, htail, add_zero]
end OlevskiiGram
