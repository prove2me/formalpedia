-- Prove2me | solution 1 for Komlos.cubeP_isDist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:11:24.651896+00:00
-- url     : https://prove2.me/submissions/25a8f68f-67b4-47b3-b4ca-a35e92444a5f

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_3f.hex_d9.Thm_Komlos_support_cubeP_subset
public import Theorems.hex_89.hex_2a.Thm_Komlos_sum_cubeF_sub_sq
public import Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum
public import Theorems.hex_56.hex_07.Thm_Komlos_support_gridF_subset
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.cubeP_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} (hN : 0 < N) : IsDist (cubeP d N) where
  nonneg g := by
    rw [cubeP_apply]
    positivity
  mass_eq := by
    rw [mass_eq_sum (support_cubeP_subset (support_gridF_subset N))]
    have hmass := sum_cubeF_sub_sq hN (0 : Fin d → ℤ)
      (K := Icc (-(gridM N : ℤ)) (gridM N))
    simp only [Pi.zero_apply, sub_zero] at hmass
    apply hmass
    intro k
    exact support_gridF_subset N
end Komlos
