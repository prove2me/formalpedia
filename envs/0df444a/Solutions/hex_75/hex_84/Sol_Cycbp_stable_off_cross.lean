-- Prove2me | solution 1 for Cycbp.stable_off_cross
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:40:35.919263+00:00
-- url     : https://prove2.me/submissions/4082734f-207c-4437-835b-9d6f32b9f938

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_49.hex_7b.Thm_Cycbp_stable_two
import Theorems.hex_54.hex_cc.Thm_Cycbp_bridge_up4

open Cycbp
universe u

theorem solution {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {a b : ℤ}
    (hya : S.Adj y (cyc hk c a)) (hxb : S.Adj x (cyc hk c b)) (hab : Odd (b - a)) :
    S.Adj x y := by
  have hx' : S.Adj x (cyc hk c (a + k - 3)) := by
    refine stable_two hk hk4 heven hst hc hcyc hx hxb ?_
    obtain ⟨m, hm⟩ := hab
    obtain ⟨n, hn⟩ := heven
    exact ⟨n - m - 2, by push_cast [hn]; omega⟩
  have := bridge_up4 hk hk4 hc hcyc hy hx hxy.symm hya hx'
  rw [hst] at this
  exact this.symm
