-- Prove2me | solution 1 for KSumFreeDilatesSharp.revMapSub_nodup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:21:57.842291+00:00
-- url     : https://prove2.me/submissions/5f96e193-9145-41fe-8485-2b437ed35e34

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_e3.hex_3e.Thm_KSumFreeDilatesSharp_listNodup_append
import Theorems.hex_f0.hex_f6.Thm_KSumFreeDilatesSharp_mem_revMapSub

open KSumFreeDilatesSharp

theorem solution (twoS : Nat) : ∀ (xs : List Nat),
    listNodup xs → (∀ b, b ∈ xs → b ≤ twoS) → listNodup (revMapSub twoS xs)
  | [], _, _ => trivial
  | x :: xs, ⟨hx, hxs⟩, hle => by
    apply listNodup_append
    · exact solution twoS xs hxs (fun b hb => hle b (List.Mem.tail _ hb))
    · exact ⟨fun h => (by cases h), trivial⟩
    · intro y hy hy2
      cases hy2 with
      | head =>
        match (mem_revMapSub twoS (twoS - x) xs).mp hy with
        | ⟨b, hb, heq⟩ =>
          have hbx : b ≤ twoS := hle b (List.Mem.tail _ hb)
          have hxx : x ≤ twoS := hle x (List.Mem.head _)
          have hbeq : b = x := by omega
          exact hx (hbeq ▸ hb)
      | tail _ h3 => cases h3
