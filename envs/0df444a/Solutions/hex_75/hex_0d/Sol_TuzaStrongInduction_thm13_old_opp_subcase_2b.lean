-- Prove2me | solution 1 for TuzaStrongInduction.thm13_old_opp_subcase_2b
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:34:28.524614+00:00
-- url     : https://prove2.me/submissions/fad0cfc5-f35c-40fd-b88c-c433e9f8d515

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution {V : Type}
    (ui xi yi z uj vj xj yj : V)
    (h_opp : sameEdge xi yi vj xj)
    (h_hit : sameEdge ui z uj yj) :
    sameEdge ui xi uj vj ∨ sameEdge ui yi uj vj ∨
    sameEdge ui xi vj yj ∨ sameEdge ui yi vj yj := by
  cases h_opp with
  | inl h1 =>
    -- xi = vj, yi = xj
    cases h_hit with
    | inl h2 =>
      -- ui = uj, z = yj => ui*xi = uj*vj
      left; left; exact ⟨h2.1, h1.1⟩
    | inr h2 =>
      -- ui = yj, z = uj => ui*xi = yj*vj = vj*yj
      right; right; left; right; exact ⟨h2.1, h1.1⟩
  | inr h1 =>
    -- xi = xj, yi = vj
    cases h_hit with
    | inl h2 =>
      -- ui = uj, z = yj => ui*yi = uj*vj
      right; left; left; exact ⟨h2.1, h1.2⟩
    | inr h2 =>
      -- ui = yj, z = uj => ui*yi = yj*vj = vj*yj
      right; right; right; right; exact ⟨h2.1, h1.2⟩
