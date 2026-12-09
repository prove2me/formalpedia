-- Prove2me | solution 1 for PolytopeDiameterCore.product_graph_metric
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:02:40.478138+00:00
-- url     : https://prove2.me/submissions/94406837-0dc8-4d2d-9f65-b91155fb7121

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem solution {V1 V2 : Type}
    (d1 : V1 → V1 → Nat) (d2 : V2 → V2 → Nat)
    (hs1 : ∀ a b, d1 a b = d1 b a) (hs2 : ∀ a b, d2 a b = d2 b a)
    (ht1 : ∀ a b c, d1 a c ≤ d1 a b + d1 b c) (ht2 : ∀ a b c, d2 a c ≤ d2 a b + d2 b c) :
    let dP := fun (p q : V1 × V2) => d1 p.1 q.1 + d2 p.2 q.2
    (∀ p q, dP p q = dP q p) ∧
    (∀ p q r, dP p r ≤ dP p q + dP q r) := by
  dsimp only
  constructor
  · intro p q; rw [hs1 p.1 q.1, hs2 p.2 q.2]
  · intro p q r
    have h1 := ht1 p.1 q.1 r.1
    have h2 := ht2 p.2 q.2 r.2
    omega
