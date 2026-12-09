-- Prove2me | solution 1 for Cycbp.bval_adj
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:12:06.087185+00:00
-- url     : https://prove2.me/submissions/f5db8d95-aca9-4517-ba79-c0b6b09bdbd5

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

theorem bval_zero {b : Blk} (bs : List Blk) (h : 1 ≤ b.len) : bval (b :: bs) 0 = b.s := by
  simp [bval, show 0 < b.len by omega, Blk.val]

end Cycbp

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u
variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem solution (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1))) :
    ∀ bs : List Blk, (∀ b ∈ bs, 1 ≤ b.len) →
      bs.IsChain (fun b b' => G.Adj (cv hk b.last) (cv hk b'.s)) →
      ∀ t, t + 1 < btot bs → G.Adj (cv hk (bval bs t)) (cv hk (bval bs (t + 1)))
  | [], _, _, t, h => by simp [btot] at h
  | b :: bs, hl, hc, t, h => by
    simp only [btot] at h
    by_cases c1 : t + 1 < b.len
    · simp only [bval, c1, show t < b.len by omega, ite_true, Blk.val]
      rcases b with ⟨s, up, len⟩
      cases up
      · simp only [Bool.false_eq_true, ite_false]
        have := (hcyc (s - ((t + 1 : ℕ) : ℤ))).symm
        rwa [show s - ((t + 1 : ℕ) : ℤ) + 1 = s - (t : ℤ) by push_cast; ring] at this
      · simp only [ite_true]
        have := hcyc (s + (t : ℤ))
        rwa [show s + (t : ℤ) + 1 = s + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
    by_cases c2 : t + 1 = b.len
    · cases bs with
      | nil => simp only [btot] at h; omega
      | cons b' bs =>
        have hb' := hl b' (by simp)
        rw [List.isChain_cons_cons] at hc
        have e1 : bval (b :: b' :: bs) t = b.last := by
          simp only [bval, show t < b.len by omega, ite_true, Blk.last]
          congr 1; omega
        have e2 : bval (b :: b' :: bs) (t + 1) = b'.s := by
          simp only [bval, show ¬ (t + 1 < b.len) by omega, ite_false, show t + 1 - b.len = 0 by omega]
          exact bval_zero bs hb'
        rw [e1, e2]
        exact hc.1
    · have ih := solution hcyc bs (fun c hc' => hl c (List.mem_cons_of_mem _ hc')) hc.tail
        (t - b.len) (by omega)
      simp only [bval, show ¬ (t < b.len) by omega, show ¬ (t + 1 < b.len) by omega, ite_false]
      rwa [show t + 1 - b.len = t - b.len + 1 by omega]
