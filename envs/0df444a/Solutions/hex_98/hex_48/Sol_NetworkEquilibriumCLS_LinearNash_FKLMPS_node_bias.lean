-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.node_bias
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:59:29.251876+00:00
-- url     : https://prove2.me/submissions/c80376b0-3855-4ac2-bae8-33b7c28340af

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem solution (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (L : List (Fin G.n)) (hL : L.Nodup)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ L then G.wt q * G.wt r else 0) (hq : 0 < G.wt q)
    (c : Bool)
    (hdom : ((L.filter (fun r => b r = c)).map G.wt).sum <
      ((L.filter (fun r => b r = !c)).map G.wt).sum) : b q = c := by
  apply NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated G.edgeW b hb q L.toFinset c
  have hc : ∑ r ∈ L.toFinsetᶜ, symW G.edgeW q r = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hN r, if_neg (by simpa using hr)]
  have key : ∀ d : Bool, ∑ r ∈ L.toFinset.filter (fun r => b r = d), symW G.edgeW q r =
      G.wt q * ((L.filter (fun r => b r = d)).map G.wt).sum := by
    intro d
    have e : L.toFinset.filter (fun r => b r = d) = (L.filter (fun r => b r = d)).toFinset := by
      ext r; simp
    rw [e, List.sum_toFinset _ (hL.filter _), ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [hN r, if_pos (List.mem_of_mem_filter hr)]
  rw [hc, add_zero, key, key]
  exact Nat.mul_lt_mul_of_pos_left hdom hq
