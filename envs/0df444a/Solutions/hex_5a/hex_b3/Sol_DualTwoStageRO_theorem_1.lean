-- Prove2me | solution 1 for DualTwoStageRO.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:43:53.678954+00:00
-- url     : https://prove2.me/submissions/eb8fd494-9741-429e-b827-22a1da8276f8

import Mathlib
import Definitions.hex_bd.hex_0f.Def_DualTwoStageRO_dualValue
import Definitions.hex_53.hex_c0.Def_DualTwoStageRO_Assumption1
import Theorems.hex_7c.hex_34.Thm_DualTwoStageRO_primalValue_eq_dualValue

open DualTwoStageRO

theorem solution {nx ny nζ m1 m2 p : ℕ} (P : Problem nx ny nζ m1 m2 p)
    (hU : P.U.Nonempty) (hf : ∀ i, ConvexOn ℝ Set.univ (P.f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (P.g i)) (hA1 : Assumption1 P) :
    (∀ x ∈ P.X, (primalValue P x < ⊤ ↔ dualValue P x < ⊤)) ∧
      (⨅ x ∈ P.X, primalValue P x) = ⨅ x ∈ P.X, dualValue P x := by
  have hpt : ∀ x ∈ P.X, primalValue P x = dualValue P x :=
    fun x hx => DualTwoStageRO.primalValue_eq_dualValue P hU hf hg x (hA1 x hx)
  refine ⟨fun x hx => by rw [hpt x hx], ?_⟩
  exact iInf_congr fun x => iInf_congr fun hx => hpt x hx
