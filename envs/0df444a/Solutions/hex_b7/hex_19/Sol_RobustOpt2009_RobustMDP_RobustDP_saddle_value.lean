-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.saddle_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:27.6219+00:00
-- url     : https://prove2.me/submissions/9e26dc89-b3fb-4b20-b536-ec56fd81397f

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_c1.hex_41.Thm_RobustOpt2009_RobustMDP_RobustDP_row_max_attained
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value
import Theorems.hex_ef.hex_f8.Thm_RobustOpt2009_RobustMDP_RobustDP_worstRows_isLeast

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u t q)
      (∑ i, q i * Robust.robustValue M t i) ∧
    IsGreatest (Set.range fun P : Robust.Nature M =>
      sInf (Set.range fun u : Robust.Control n m N => Robust.costFrom M.toData u P.val t q))
      (∑ i, q i * Robust.robustValue M t i) := by
  obtain ⟨hle, hgv, ⟨u0, hu0⟩⟩ := RobustDP.robust_value_vs_policy_value M
  have wc : ∀ u : Robust.Control n m N,
      Robust.worstCost M u t q = ∑ i, q i * Robust.policyValue M u t i :=
    fun u => (RobustDP.policy_evaluation M u t q hq).csSup_eq
  have wc0 : Robust.worstCost M u0 t q = ∑ i, q i * Robust.robustValue M t i := by
    rw [wc u0, hgv u0 hu0]
  refine ⟨⟨⟨u0, wc0⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [wc u]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle u t i) (hq i)
  · have := fun (s : Fin N) (i : Fin n) (a : Fin m) =>
      RobustDP.row_max_attained (M.rows s i a) (M.rows_nonempty s i a) (M.rows_closed s i a)
        (M.rows_simplex s i a) (Robust.robustValue M (s.val + 1))
    choose f hf1 hf2 using this
    refine ⟨⟨f, hf1⟩, ?_⟩
    exact (RobustDP.worstRows_isLeast M ⟨f, hf1⟩ hf2 t q hq).csInf_eq
  · rintro _ ⟨P, rfl⟩
    simp only
    have hb : BddBelow (Set.range fun u : Robust.Control n m N =>
        Robust.costFrom M.toData u P.val t q) := (Set.finite_range _).bddBelow
    calc sInf (Set.range fun u : Robust.Control n m N => Robust.costFrom M.toData u P.val t q)
        ≤ Robust.costFrom M.toData u0 P.val t q := csInf_le hb ⟨u0, rfl⟩
      _ ≤ ∑ i, q i * Robust.policyValue M u0 t i :=
          (RobustDP.policy_evaluation M u0 t q hq).2 ⟨P, rfl⟩
      _ = _ := by rw [hgv u0 hu0]
