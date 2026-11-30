-- Prove2me | solution 1 for RamanujanNested.rollUpN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:29.448836+00:00
-- url     : https://prove2.me/submissions/0de7e164-515a-4cc9-8293-5a0729e7f52b

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) :
    ∀ (d : ℕ) (a : ℕ → ℝ) (T : ℝ), 0 ≤ T → (∀ k, 0 ≤ a k) → 0 ≤ rollUpN n a T d := by
  intro d
  induction d with
  | zero => intro a T hT _; exact hT
  | succ m ih =>
    intro a T hT ha
    rw [rollUpN_succ]
    have hinner := ih (fun k => a (k + 1)) T hT (fun k => ha (k + 1))
    have ha1 := ha 1
    have hradicand : 0 ≤ 1 + a 1 * rollUpN n (fun k => a (k + 1)) T m :=
      add_nonneg zero_le_one (mul_nonneg ha1 hinner)
    exact Real.rpow_nonneg hradicand _
end RamanujanNested
