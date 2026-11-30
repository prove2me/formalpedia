-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.normalizeQ_kkt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:24:11.315242+00:00
-- url     : https://prove2.me/submissions/83ac4ab7-6381-491c-881a-b5147f8069d2

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

open NetworkEquilibriumCLS.LinearNash

theorem solution : ∀ (m : ℕ) (p : Quadratic m),
    IsNormalized (normalizeQ p) ∧ ∀ z : Fin m → ℝ, (QuadraticKKT (normalizeQ p) z ↔ QuadraticKKT p z) := by
  intro m p
  have hlam : (1 : ℚ) ≤ diagScale p := one_le_diagScale p
  have hpos : (0 : ℚ) < diagScale p := by linarith
  have hmem : ∀ i, |p.Q i i| ≤ diagScale p := by
    intro i
    have key : ∀ (l : List ℚ) (a : ℚ), a ∈ l → a ≤ l.foldr max 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro a ha
        simp only [List.foldr_cons]
        rcases List.mem_cons.1 ha with rfl | ha
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih a ha)
    exact key _ _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine ⟨fun i => ?_, fun z => ?_⟩
  · show |p.Q i i / diagScale p| ≤ 1
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hmem i
  · have hg : ∀ i, sourceGradient (normalizeQ p) z i = sourceGradient p z i / (diagScale p : ℝ) := by
      intro i
      simp only [sourceGradient, normalizeQ, Rat.cast_div]
      rw [add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hposR : (0 : ℝ) < (diagScale p : ℝ) := by exact_mod_cast hpos
    unfold QuadraticKKT BoxSigns
    simp only [hg]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    refine and_congr (imp_congr Iff.rfl ?_) (imp_congr Iff.rfl ?_)
    · rw [div_le_iff₀ hposR, zero_mul]
    · rw [neg_zero, le_div_iff₀ hposR, zero_mul]
