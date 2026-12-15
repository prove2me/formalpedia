-- Prove2me | solution 1 for LangtonsAnt.run_stretch_low
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:51.192663+00:00
-- url     : https://prove2.me/submissions/1ff03b34-3daa-4cb6-beec-b340a873cfd9

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_84.hex_86.Thm_LangtonsAnt_step_stretch

open LangtonsAnt in
theorem solution (L : Leveling) (s : Int) :
    ∀ (k : Nat) (σ : State), (∀ i, i < k → L.lev (run i σ).pos < s - 4) → L.lev (run k σ).pos < s →
      run k (stretch L s σ) = stretch L s (run k σ)
| 0, _, _, _ => rfl
  | k + 1, σ, h, hk => by
    have h0 : L.lev σ.pos < s - 4 := h 0 (by omega)
    have h1 : L.lev (step σ).pos < s := by
      cases k with
      | zero => exact hk
      | succ k =>
        have := h 1 (by omega)
        rw [run_one] at this
        omega
    rw [run_succ, step_stretch L s σ (Or.inl ⟨h0, h1⟩), run_succ]
    exact solution L s k (step σ) (fun i hi => h (i + 1) (by omega)) hk
