-- Prove2me | solution 1 for LosslessQLTC.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:15:41.803202+00:00
-- url     : https://prove2.me/submissions/ed92df08-aeb8-414f-9a9a-325bf8d94ffa

import Mathlib
import Definitions.hex_59.hex_36.Def_LosslessQLTC_rev

open LosslessQLTC

theorem solution {k : ℕ} (X : SquareComplex k) :
    (∀ (s t : ℕ) (h : s + t = k) (v : Level X s), (revLevel X s t h v).1 = v.1) ∧
    (∀ (s t : ℕ) (h : s + 1 + t = k) (f : Level X (s + 1) → ZMod 2) (u : Level X s),
      partialMap X s f u =
        delta (rev X) t (f ∘ (revLevel X (s + 1) t h).symm)
          (revLevel X s (t + 1) (by omega) u)) ∧
    (rev X).D = X.D' ∧ (rev X).D' = X.D := by
  refine ⟨fun _ _ _ _ => rfl, fun s t h f u => ?_, rfl, rfl⟩
  simp only [partialMap, delta, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  exact Fintype.sum_equiv (revLevel X (s + 1) t h) _ _ fun v => rfl
