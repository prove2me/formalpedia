-- Prove2me | solution 1 for Komlos.snd_eq_zero_or_one_of_mem_support_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:01:00.459824+00:00
-- url     : https://prove2.me/submissions/f5ad5b57-3ca6-4156-9f76-b0f0c0f766ba

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]
namespace Komlos
theorem _root_.solution {v : E} {P : E →₀ ℝ} {y : E × ℝ}
    (hy : y ∈ (split v P).support) : y.2 = 0 ∨ y.2 = 1 := by
  obtain ⟨x, b⟩ := y
  by_contra! h
  exact Finsupp.mem_support_iff.1 hy (split_apply_of_ne v P h.1 h.2 x)
end Komlos
