-- Prove2me | solution 1 for OrientedProductFreeDichotomy.pf_disjoint_translate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:43:08.444927+00:00
-- url     : https://prove2.me/submissions/561f2ed9-3a86-4782-9117-b99d265b703d

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {G : Type} (Gops : GroupOps G) (S : G → Prop)
    (hPF : IsProductFree Gops S) :
    (¬ S Gops.one) ∧ (∀ s t : G, S s → S t → ¬ S (Gops.mul s t)) := by
  refine ⟨?_, fun s t hs ht => hPF s t hs ht⟩
  intro h1
  have := hPF Gops.one Gops.one h1 h1
  rw [Gops.one_mul] at this
  exact this h1
