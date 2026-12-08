-- Prove2me | solution 1 for UnambiguousHierCore.unambiguous_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:04:32.648345+00:00
-- url     : https://prove2.me/submissions/aea22b4e-ee93-4148-865d-4b912b13f439

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution {X W1 W2 : Type}
    (P : X → W1 → Prop) (Q : X → W2 → Prop) (R : X → W1 → W2 → Prop)
    (hP : IsUnambiguous P) (hQ : IsUnambiguous Q)
    (hR : ∀ x w1, IsUnambiguous (fun (_ : Unit) w2 => R x w1 w2)) :
    IsUnambiguous (fun x (p : W1 × W2) => P x p.1 ∧ Q x p.2) ∧
    IsUnambiguous (fun x (p : W1 × W2) => P x p.1 ∧ R x p.1 p.2) := by
  constructor
  · intro x p1 p2 ⟨hp1, hq1⟩ ⟨hp2, hq2⟩
    have h1 := hP x p1.1 p2.1 hp1 hp2
    have h2 := hQ x p1.2 p2.2 hq1 hq2
    cases p1; cases p2; dsimp at h1 h2; rw [h1, h2]
  · intro x p1 p2 ⟨hp1, hr1⟩ ⟨hp2, hr2⟩
    have h1 := hP x p1.1 p2.1 hp1 hp2
    cases p1; cases p2; dsimp at h1 hr1 hr2
    subst h1
    have h2 := hR x _ () _ _ hr1 hr2
    rw [h2]
