-- Prove2me | solution 1 for CongruencyTU.lemma_54_extremes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:40:54.738717+00:00
-- url     : https://prove2.me/submissions/35f0a77c-5d92-41e2-8ccb-e266fb90868b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e0.hex_fe.Def_CongruencyTU_Sums
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Theorems.hex_cf.hex_b5.Thm_CongruencyTU_lemma_54_system_tu
import Theorems.hex_84.hex_d7.Thm_CongruencyTU_lemma_54_extremes_of_tu

open Matrix CongruencyTU

theorem solution :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Lemma16Bounds ℓ u →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u) p q ∧
      ∃ ℓ' u' : Fin 3 → ℤ, detOut P (F.enc ++ encVec ℓ ++ encVec u) p = encVec ℓ' ++ encVec u' ∧
        ((F.narrowed ℓ u = ∅ ∧ hexagon ℓ' u' = ∅ ∧ ∀ i, u' i - ℓ' i ≤ (F.m : ℤ) - F.R.card) ∨
          ∀ i : Fin 3,
            (∀ z ∈ F.narrowed ℓ u, ℓ' i ≤ ![z.1 + z.2, z.1, z.2] i ∧ ![z.1 + z.2, z.1, z.2] i ≤ u' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = ℓ' i) ∧
            (∃ z ∈ F.narrowed ℓ u, ![z.1 + z.2, z.1, z.2] i = u' i)) := by
  obtain ⟨P, p, q, hP⟩ := lemma_54_extremes_of_tu
  exact ⟨P, p, q, fun F ℓ u hF hL => hP F ℓ u hF hL (lemma_54_system_tu F hF)⟩
