-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.single_tail_network_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:13:34.454739+00:00
-- url     : https://prove2.me/submissions/bf44cdec-da33-4cc9-987c-ba22be94b8c2

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution :
    -- a = 0, b = 1, c = 2: a ⇄ b with six units each way, a → c with six, c → a and c → b with three
    let G : Network := ⟨{0, 1, 2},
      [⟨0, 1, 6⟩, ⟨1, 0, 6⟩, ⟨0, 2, 6⟩, ⟨2, 0, 3⟩, ⟨2, 1, 3⟩]⟩
    -- threshold τ = 5; the test uses w(u, C) for a single original tail u
    -- singleton stage: a ⇄ b and a → c are quotient edges, the arcs out of c are individually light
    (5 < weight G {0} {1} ∧ 5 < weight G {1} {0} ∧ 5 < weight G {0} {2}) ∧
    (weight G {2} {0} ≤ 5 ∧ weight G {2} {1} ≤ 5) ∧
    -- after a and b merge, the six units sent by c give the reverse quotient edge {c} → {a, b}
    5 < weight G {2} {0, 1} ∧
    -- variant: if the two contributions of three come from different tails c₁ = 2, c₂ = 3 ...
    let G' : Network := ⟨{0, 1, 2, 3},
      [⟨0, 1, 6⟩, ⟨1, 0, 6⟩, ⟨0, 2, 6⟩, ⟨0, 3, 6⟩, ⟨2, 0, 3⟩, ⟨3, 1, 3⟩]⟩
    -- ... the part {c₁, c₂} sends six into {a, b}, but no single tail exceeds the threshold ...
    5 < weight G' {2, 3} {0, 1} ∧ weight G' {2} {0, 1} ≤ 5 ∧ weight G' {3} {0, 1} ≤ 5 ∧
    -- ... and for a cut with the tails on opposite sides, only one contribution crosses into
    -- the contained target part {a, b}
    weight G' (G'.vertices \ {0, 1, 3}) {0, 1} = 3 := by
  intro G
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [weight, G] <;> norm_num
