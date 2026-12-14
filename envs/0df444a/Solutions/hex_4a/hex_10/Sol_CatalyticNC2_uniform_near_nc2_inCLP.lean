-- Prove2me | solution 1 for CatalyticNC2.uniform_near_nc2_inCLP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:12:21.56762+00:00
-- url     : https://prove2.me/submissions/e376b89f-acf9-4a77-9a3b-aa3a18df304b

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Theorems.hex_78.hex_7f.Thm_CatalyticNC2_uniform_near_nc2_in_catalytic_logspace

open CatalyticNC2 CatalyticMatching.General

namespace UniCLP

theorem eval_poly (c n : ℕ) :
    ((Polynomial.X + Polynomial.C 2) ^ c : Polynomial ℕ).eval n = (n + 2) ^ c := by
  simp

end UniCLP

open UniCLP in
theorem solution (A : List Bool → Prop) (a : ℕ)
    (hA : UniformDepth A fun n =>
      a * (CatalyticMatching.General.logBudget n) ^ 2 /
        Nat.log 2 (CatalyticMatching.General.logBudget n)) :
    CatalyticMatching.General.InCLP (fun _ => True)
      (fun x out => ∃ v : Bool, out = [v] ∧ (v = true ↔ A x)) := by
  obtain ⟨M, c, h⟩ := uniform_near_nc2_in_catalytic_logspace A a hA
  refine ⟨M, max c 1, c, (Polynomial.X + Polynomial.C 2) ^ c, le_max_right _ _, ?_⟩
  intro x _ τ hτ
  rw [eval_poly] at hτ
  obtain ⟨v, hv, t, ht, cfg, hrun, hst, hcat, hout, hwb⟩ := h x τ hτ
  refine ⟨t, ?_, cfg, hrun, hst, hcat, ⟨v, hout, hv⟩, ?_⟩
  · exact ht.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb s hs cf hcf) (Nat.mul_le_mul_right _ (le_max_left _ _))
