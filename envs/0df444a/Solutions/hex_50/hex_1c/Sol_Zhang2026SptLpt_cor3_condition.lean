-- Prove2me | solution 1 for Zhang2026SptLpt.cor3_condition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:25:15.227851+00:00
-- url     : https://prove2.me/submissions/bcfb185e-05fa-41da-bb2c-ca45939ff45a

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib
open Zhang2026SptLpt

open Finset Filter Topology

theorem solution {m : ℕ} (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) :
    (2 * 1 - 1 : ℝ) * s ⟨m - 1, by omega⟩ < ∑ i, s i := by
  have h := Finset.sum_erase_add (univ : Finset (Fin m)) s (Finset.mem_univ ⟨m - 1, by omega⟩)
  have hpos : 0 < ∑ i ∈ (univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩, s i := by
    apply Finset.sum_pos (fun i _ => hs i)
    refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h0; have := congrArg Fin.val h0; simp at this; omega
  norm_num; linarith


