-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:14:10.532515+00:00
-- url     : https://prove2.me/submissions/92f71f7c-ace0-4da6-9879-29e2702a76ff

import Mathlib
set_option autoImplicit false
open Set

theorem solution {a : Type} (A : Set a) : A ∩ Aᶜ = ∅ := by
  exact Set.inter_compl_self A
