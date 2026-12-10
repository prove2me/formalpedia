-- Prove2me | solution 1 for Cycbp.evenK_oddJ_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:08:07.422361+00:00
-- url     : https://prove2.me/submissions/fb2117db-e80e-436f-9d3d-69096784e413

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp
open SimpleGraph

theorem mod_one_par (k : Nat) (hke : k % 2 = 0) (a b : Nat) (ha : a < k) (hb : b < k)
    (h : ((b : Int) - a) % k = 1) : (a + b) % 2 = 1 := by
  have hk : (0:Int) < k := by omega
  by_cases hab : a ≤ b
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; omega
  · have : ((b : Int) - a) % k = ((b:Int) - a + k) % k := by
      rw [Int.add_emod_right]
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

theorem jg_par (k j : Nat) (hke : k % 2 = 0) (hjo : j % 2 = 1) (hjk : j + 2 ≤ k)
    (u v : Fin k) (h : (Jg k j).Adj u v) : (u.val + v.val) % 2 = 1 := by
  obtain ⟨_, h | h | h | h⟩ := h
  · exact mod_one_par k hke u v u.2 v.2 h
  · have := mod_one_par k hke v u v.2 u.2 h; omega
  · omega
  · omega

theorem walk_par (k : Nat) (G : SimpleGraph (Fin k))
    (hG : ∀ u v, G.Adj u v → (u.val + v.val) % 2 = 1) :
    ∀ (u v : Fin k) (p : G.Walk u v), (u.val + v.val + p.length) % 2 = 0 := by
  intro u v p
  induction p with
  | nil => simp; omega
  | cons h p ih => have := hG _ _ h; simp only [SimpleGraph.Walk.length_cons]; omega

theorem proc_par (k j : Nat) (hke : k % 2 = 0) (hjo : j % 2 = 1) (hjk : j + 2 ≤ k) :
    ∀ i (u v : Fin k), (proc k (Jg k j) i).Adj u v → (u.val + v.val) % 2 = 1 := by
  intro i
  induction i with
  | zero => intro u v h; exact jg_par k j hke hjo hjk u v h
  | succ i ih =>
    intro u v h
    have h' : (step k (proc k (Jg k j) i)).Adj u v := by
      simpa [proc, Function.iterate_succ_apply'] using h
    rcases h' with h | ⟨_, p, _, hl⟩
    · exact ih u v h
    · have := walk_par k _ ih u v p
      omega

end Cycbp

open Cycbp

theorem solution {k j : Nat} (hk6 : 6 ≤ k) (hke : k % 2 = 0) (hj2 : 2 ≤ j)
    (hjo : j % 2 = 1) (hjk : j + 2 ≤ k) (i : Nat) : proc k (Jg k j) i ≠ ⊤ := by
  intro h
  have := proc_par k j hke hjo hjk i ⟨0, by omega⟩ ⟨2, by omega⟩
  rw [h] at this
  have := this (by simp [Fin.ext_iff])
  simp at this
