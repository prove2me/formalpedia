-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.adaptive_forall
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:07:32.827762+00:00
-- url     : https://prove2.me/submissions/036aafc3-494e-4384-8059-3096c891ff2a

import Mathlib

set_option autoImplicit false

theorem solution {S Q A : Type} (s : S) (answer : S → Q → A) (correct : Q → A → Prop)
    (hall : ∀ q, correct q (answer s q)) (σ : List (Q × A) → Q) :
    ∀ k : ℕ, correct (σ ((List.range k).foldl
        (fun h _ => h ++ [(σ h, answer s (σ h))]) []))
      (answer s (σ ((List.range k).foldl (fun h _ => h ++ [(σ h, answer s (σ h))]) []))) :=
  fun _ => hall _
