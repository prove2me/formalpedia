-- Prove2me | solution 1 for SunflowerBehrendV2.abbott_hanson_exponential_power
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:57:06.175969+00:00
-- url     : https://prove2.me/submissions/0602def3-2008-4b21-bc26-c6e7996992db

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_05.hex_d2.Thm_SunflowerBehrendV2_abbott_hanson_supermultiplicativity
import Theorems.hex_7e.hex_6d.Thm_SunflowerBehrendV2_familyProduct_uniform_and_distinct
import Theorems.hex_c6.hex_4d.Thm_SunflowerBehrendV2_length_familyProduct
import Theorems.hex_89.hex_f4.Thm_SunflowerBehrendV2_mem_familyProduct
import Theorems.hex_4f.hex_6f.Thm_SunflowerBehrendV2_mem_shiftSet

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {r U k0 : Nat} {F0 : List (List Nat)}
    (hr : 2 ≤ r)
    (hFU : ∀ A ∈ F0, ∀ x ∈ A, x < U)
    (hFk : AllUniform k0 F0) (hFdist : PairwiseDistinctSets F0)
    (hFfree : SunflowerFree r F0) (t : Nat) :
    ∃ (Ut : Nat) (Ft : List (List Nat)),
      Ft.length = F0.length ^ t ∧
      AllUniform (t * k0) Ft ∧
      PairwiseDistinctSets Ft ∧
      SunflowerFree r Ft ∧
      (∀ A ∈ Ft, ∀ x ∈ A, x < Ut) := by
  induction t with
  | zero =>
      refine ⟨0, [[]], by simp, ?_, ?_, ?_, ?_⟩
      · intro S hS
        simp only [List.mem_singleton] at hS
        subst hS
        exact ⟨trivial, by simp⟩
      · simp [PairwiseDistinctSets]
      · intro P hP hSF
        rcases hSF with ⟨hPlen, hPdist, _⟩
        have h0 : 0 < P.length := by omega
        have h1 : 1 < P.length := by omega
        have hS0 : P.get ⟨0, h0⟩ = [] := by
          have := hP _ (List.get_mem P ⟨0, h0⟩)
          simpa using this
        have hS1 : P.get ⟨1, h1⟩ = [] := by
          have := hP _ (List.get_mem P ⟨1, h1⟩)
          simpa using this
        apply hPdist 0 1 h0 h1 (by omega)
        rw [hS0, hS1]
        intro x; exact Iff.rfl
      · intro A hA x hx
        simp only [List.mem_singleton] at hA
        subst hA; cases hx
  | succ t' ih =>
      rcases ih with ⟨Ut, Ft, hlen, hunif, hdist, hfree, hbound⟩
      refine ⟨Ut + U, familyProduct Ut Ft F0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [length_familyProduct, hlen, Nat.pow_succ]
      · have hprod := familyProduct_uniform_and_distinct hbound hunif hFk hdist hFdist
        have hk_eq : (t' + 1) * k0 = t' * k0 + k0 := Nat.succ_mul t' k0
        rw [hk_eq]
        exact hprod.2.1
      · exact (familyProduct_uniform_and_distinct hbound hunif hFk hdist hFdist).2.2
      · exact abbott_hanson_supermultiplicativity hbound hunif hFk hfree hFfree
      · intro S hS x hx
        rcases mem_familyProduct.mp hS with ⟨A, hA, B, hB, rfl⟩
        rcases List.mem_append.mp hx with hxA | hxB
        · have := hbound A hA x hxA; omega
        · rcases mem_shiftSet.mp hxB with ⟨y, hyB, rfl⟩
          have := hFU B hB y hyB; omega
