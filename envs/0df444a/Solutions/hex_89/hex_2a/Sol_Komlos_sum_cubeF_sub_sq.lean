-- Prove2me | solution 1 for Komlos.sum_cubeF_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:05:01.926693+00:00
-- url     : https://prove2.me/submissions/a9adcabe-3ae4-4ee7-b476-175b7efb15de

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Theorems.hex_6a.hex_f4.Thm_Komlos_sum_cubeF_sub_mul_cubeF_sub
public import Theorems.hex_4e.hex_0c.Thm_Komlos_sum_gridF_sub_sq


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} (hN : 0 < N) (a : Fin d → ℤ) {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ gridF N (j - a k)) ⊆ K) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), cubeF d N (g - a) ^ 2 = 1 := by
  simp_rw [sq, sum_cubeF_sub_mul_cubeF_sub, ← sq, sum_gridF_sub_sq hN _ (hK _), prod_const_one]
end Komlos
