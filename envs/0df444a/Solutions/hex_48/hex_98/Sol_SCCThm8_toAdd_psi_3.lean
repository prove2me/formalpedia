-- Prove2me | solution 3 for SCCThm8.toAdd_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:30.653029+00:00
-- url     : https://prove2.me/submissions/08d7ef67-7f86-4796-a4d3-07109b0b2a3a

module
public import Definitions.hex_07.hex_f9.Def_SCCThm8_Rigidity
public import Definitions.hex_22.hex_f9.Def_SCCThm8_Counting
public import Definitions.hex_2c.hex_86.Def_SCCThm8_Degeneration
set_option autoImplicit true
@[expose] public section
public section
open SCCThm8
open Finset
theorem solution {n : ℕ} (u : Fin n → Multiplicative ℤ) (e : Fin n → ℤ) :
    Multiplicative.toAdd (psi u e) = ∑ i, e i * Multiplicative.toAdd (u i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Multiplicative.toAdd; try unfold psi; first | rfl | omega | ring | norm_num | simp_all | grind)
