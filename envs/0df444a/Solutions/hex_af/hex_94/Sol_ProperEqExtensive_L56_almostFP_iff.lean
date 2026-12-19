-- Prove2me | solution 1 for ProperEqExtensive.L56.almostFP_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:58:32.347744+00:00
-- url     : https://prove2.me/submissions/acb5913e-a354-48db-952b-a6557cb56bf4

import Mathlib
import Definitions.hex_df.hex_cd.Def_ProperEqExtensive_L56Clauses
import Theorems.hex_05.hex_ae.Thm_ProperEqExtensive_L56_clauses_iff_values

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem almostFP_iff' (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (x : Fin n → ℝ) (ε' : ℝ) :
    (∃ y : ℕ → ℝ, C.Clauses (Circuit.extend x) y ∧
        ∑ o : Fin n, (x o - y (C.outs.getD o 0)) ^ 2 ≤ ε' ^ 2) ↔
      ∑ o : Fin n, (x o - C.toFun n x o) ^ 2 ≤ ε' ^ 2 := by
  have hW := hC.1
  have hout : ∀ o : Fin n, C.outs.getD o 0 < C.gates.length := by
    intro o
    apply hW.2
    have : (o : ℕ) < C.outs.length := by rw [hC.2.2]; exact o.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, List.getElem_mem]
  have hval : ∀ y : ℕ → ℝ, C.Clauses (Circuit.extend x) y →
      ∀ o : Fin n, y (C.outs.getD o 0) = C.toFun n x o := by
    intro y hy o
    rw [(clauses_iff_values C hW _ y).1 hy _ (hout o)]
    rfl
  constructor
  · rintro ⟨y, hy, hle⟩
    have : ∀ o : Fin n, (x o - y (C.outs.getD o 0)) ^ 2 = (x o - C.toFun n x o) ^ 2 :=
      fun o => by rw [hval y hy o]
    simp only [this] at hle
    exact hle
  · intro h
    refine ⟨fun i => (C.values (Circuit.extend x)).getD i 0,
      (clauses_iff_values C hW _ _).2 (fun i _ => rfl), ?_⟩
    simpa [Circuit.toFun, Circuit.outVal] using h

end ProperEqExtensive.L56

open ProperEqExtensive in
theorem solution (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (x : Fin n → ℝ) (ε' : ℝ) :
    (∃ y : ℕ → ℝ, C.Clauses (Circuit.extend x) y ∧
        ∑ o : Fin n, (x o - y (C.outs.getD o 0)) ^ 2 ≤ ε' ^ 2) ↔
      ∑ o : Fin n, (x o - C.toFun n x o) ^ 2 ≤ ε' ^ 2 :=
  ProperEqExtensive.L56.almostFP_iff' C n hC x ε'
