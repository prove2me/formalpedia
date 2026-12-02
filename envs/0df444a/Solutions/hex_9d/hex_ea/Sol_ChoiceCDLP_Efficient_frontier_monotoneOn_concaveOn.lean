-- Prove2me | solution 1 for ChoiceCDLP.Efficient.frontier_monotoneOn_concaveOn
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:36:42.332481+00:00
-- url     : https://prove2.me/submissions/1c342ce4-e209-4f5a-9c10-5901bb3e2925

import Definitions.hex_a0.hex_e1.Def_ChoiceCDLP_Efficient_ChoiceNetwork
import Definitions.hex_26.hex_2e.Def_ChoiceCDLP_Efficient_frontier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Convex.Function
set_option autoImplicit false
noncomputable section
namespace Round3Frontier
open ChoiceCDLP.Efficient

private def values {m n : ℕ} (N : ChoiceNetwork m n) (q : Fin m → ℝ) : Set ℝ :=
  {v : ℝ | ∃ α : Finset (Fin n) → ℝ,
    (∀ S, 0 ≤ α S) ∧ (∑ S, α S) = 1 ∧
    (∑ S, α S • consumption N S) ≤ q ∧
    v = ∑ S, α S * revenue N S}

private lemma nonempty_values {m n : ℕ} (N : ChoiceNetwork m n) (q : Fin m → ℝ)
    (hq : 0 ≤ q) : (values N q).Nonempty := by
  classical
  have hP : N.P ∅ = 0 := by
    funext j
    exact N.P_eq_zero_of_not_mem ∅ j (by simp)
  have hQ : consumption N ∅ = 0 := by simp [consumption, hP]
  refine ⟨0, fun S => if S = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro S
    dsimp only
    split_ifs <;> norm_num
  · simp
  · simpa [hQ] using hq
  · simp [revenue]

private lemma bounded_values {m n : ℕ} (N : ChoiceNetwork m n) (q : Fin m → ℝ) :
    BddAbove (values N q) := by
  refine ⟨∑ S : Finset (Fin n), |revenue N S|, ?_⟩
  rintro v ⟨α, ha, hs, -, rfl⟩
  apply Finset.sum_le_sum
  intro S _
  have ha1 : α S ≤ 1 := by
    have h : α S ≤ ∑ B, α B := Finset.single_le_sum (fun B _ => ha B) (Finset.mem_univ S)
    rwa [hs] at h
  calc
    α S * revenue N S ≤ α S * |revenue N S| := mul_le_mul_of_nonneg_left (le_abs_self _) (ha S)
    _ ≤ 1 * |revenue N S| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    _ = |revenue N S| := one_mul _

private lemma mix_values {m n : ℕ} (N : ChoiceNetwork m n) (q q' : Fin m → ℝ)
    (u v a b : ℝ) (hu : u ∈ values N q) (hv : v ∈ values N q')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * u + b * v ∈ values N (a • q + b • q') := by
  obtain ⟨α, hα, hαsum, hαq, hu⟩ := hu
  obtain ⟨β, hβ, hβsum, hβq, hv⟩ := hv
  refine ⟨fun S => a * α S + b * β S, ?_, ?_, ?_, ?_⟩
  · intro S
    exact add_nonneg (mul_nonneg ha (hα S)) (mul_nonneg hb (hβ S))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hαsum, hβsum]
    simpa using hab
  · intro i
    have hαi := hαq i
    have hβi := hβq i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hαi hβi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    change (∑ S : Finset (Fin n), (a * α S + b * β S) * consumption N S i) ≤ a * q i + b * q' i
    calc
      (∑ S : Finset (Fin n), (a * α S + b * β S) * consumption N S i) =
          a * (∑ S, α S * consumption N S i) + b * (∑ S, β S * consumption N S i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun S _ => by ring)
      _ ≤ a * q i + b * q' i := add_le_add
        (mul_le_mul_of_nonneg_left hαi ha) (mul_le_mul_of_nonneg_left hβi hb)
  · rw [hu, hv]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)

end Round3Frontier

open ChoiceCDLP.Efficient Round3Frontier in
theorem solution {m n : ℕ} (N : ChoiceNetwork m n) :
    MonotoneOn (frontier N) (Set.Icc (0 : Fin m → ℝ) 1) ∧
      ConcaveOn ℝ (Set.Icc (0 : Fin m → ℝ) 1) (frontier N) := by
  constructor
  · intro q hq q' hq' hqq'
    apply csSup_le (nonempty_values N q hq.1)
    rintro u ⟨α, hα, hs, hαq, hu⟩
    exact le_csSup (bounded_values N q') ⟨α, hα, hs, hαq.trans hqq', hu⟩
  · refine ⟨convex_Icc _ _, ?_⟩
    intro q hq q' hq' a b ha hb hab
    change a * frontier N q + b * frontier N q' ≤ frontier N (a • q + b • q')
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u, hu, hqu⟩ := exists_lt_of_lt_csSup (nonempty_values N q hq.1)
      (show frontier N q - ε < sSup (values N q) by change frontier N q - ε < frontier N q; linarith)
    obtain ⟨v, hv, hqv⟩ := exists_lt_of_lt_csSup (nonempty_values N q' hq'.1)
      (show frontier N q' - ε < sSup (values N q') by change frontier N q' - ε < frontier N q'; linarith)
    have hm : a * u + b * v ≤ frontier N (a • q + b • q') :=
      le_csSup (bounded_values N _) (mix_values N q q' u v a b hu hv ha hb hab)
    have h1 := mul_le_mul_of_nonneg_left hqu.le ha
    have h2 := mul_le_mul_of_nonneg_left hqv.le hb
    nlinarith
