-- Prove2me | solution 1 for IntervalOrderBalance.gap2_not_both
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:21:13.443754+00:00
-- url     : https://prove2.me/submissions/cf1b7b1d-05d6-44b5-8293-cbfbbeff21a8

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution {α : Type} (lt : α → α → Prop)
    (htrans : ∀ u v w, lt u v → lt v w → lt u w)
    {x y z : α} (hnxy : ¬ lt x y) :
    ¬ (lt x z ∧ lt z y) :=
  fun ⟨hxz, hzy⟩ => hnxy (htrans x z y hxz hzy)
