-- Prove2me | solution 1 for KrohnRhodes.exists_nonunit_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:06:32.82183+00:00
-- url     : https://prove2.me/submissions/8ce9cb50-8aae-4c8b-9835-8eafca8168c9

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Mathlib
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Definitions.hex_d6.hex_e7.Def_KrohnRhodes_PrimeDecomposition

set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution {M : Type} [Monoid M] {A : Finset M}
    (hA : Submonoid.closure (A : Set M) = ⊤) (hM : ∃ m : M, ¬ IsUnit m) :
    ∃ c ∈ A, ¬ IsUnit c := by
  by_contra h
  push Not at h
  obtain ⟨m, hm⟩ := hM
  refine hm ?_
  clear hm
  have hmem : m ∈ Submonoid.closure (A : Set M) := by
    rw [hA]; exact Submonoid.mem_top m
  induction hmem using Submonoid.closure_induction with
  | mem x hx => exact h x hx
  | one => exact isUnit_one
  | mul x y hx hy ihx ihy => exact ihx.mul ihy
end KrohnRhodes
