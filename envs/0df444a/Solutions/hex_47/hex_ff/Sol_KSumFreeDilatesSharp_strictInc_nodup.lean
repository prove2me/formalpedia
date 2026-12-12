-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_nodup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:20:50.434883+00:00
-- url     : https://prove2.me/submissions/290b4e3a-ec16-4f7b-90b0-67234b354a60

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_b4.hex_1c.Thm_KSumFreeDilatesSharp_strictInc_nodup_mem_gt

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat), strictIncFrom p xs → listNodup xs
  | _, [], _ => trivial
  | p, x :: xs, ⟨_, htail⟩ => by
    refine ⟨?_, solution x xs htail⟩
    intro hmem
    have hlt := strictInc_nodup_mem_gt x xs htail x hmem
    exact Nat.lt_irrefl x hlt
