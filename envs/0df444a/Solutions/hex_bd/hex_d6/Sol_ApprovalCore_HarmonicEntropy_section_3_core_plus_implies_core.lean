-- Prove2me | solution 1 for ApprovalCore.HarmonicEntropy.section_3_core_plus_implies_core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:13.974937+00:00
-- url     : https://prove2.me/submissions/e8970f44-5410-4665-a0fe-97e54b3a3797

import Definitions.hex_68.hex_72.Def_ApprovalCore_HarmonicEntropy_Election
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open ApprovalCore.HarmonicEntropy

theorem solution {n m : ℕ} (I : Instance n m) (q : ℝ)
    (hq₁ : (n : ℝ) / ((I.k : ℝ) + 1) < q) (hq₂ : q ≤ (n : ℝ) / (I.k : ℝ))
    (W : Finset (Fin m)) (hW : SatisfiesCorePlus I q W) :
    InCore I q W := by
  classical
  refine ⟨hW.1, ?_⟩
  intro S hS
  obtain ⟨⟨i₀, hi₀⟩, T, hprice, himprove⟩ := hS
  let y := fun i : Fin n => if i ∈ S then (1 : ℝ) else 0
  let z := fun c : Fin m => if c ∈ T then (1 : ℝ) else 0
  have count {α : Type} [DecidableEq α] (U V : Finset α) :
      (∑ c ∈ U, if c ∈ V then (1 : ℝ) else 0) = ((U ∩ V).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
  have hz (c) : 0 ≤ z c := by simp [z]; split <;> simp
  apply hW.2 y z
  refine ⟨fun i => ?_, ?_, hz, ?_, ?_⟩
  · dsimp [y]; split <;> simp
  · intro he
    simpa [y, hi₀] using congrFun he i₀
  · simpa [y, z, count] using hprice
  · intro i
    by_cases hi : i ∈ S
    · have hmin (c) : min 1 (z c) = z c := by dsimp [z]; split <;> simp
      simp only [hmin, y, hi, if_true, mul_one]
      rw [add_comm, Finset.sum_inter_add_sum_sdiff, show (∑ c ∈ I.A i, z c) = _ from count (I.A i) T]
      exact_mod_cast himprove i hi
    · simp only [y, hi, if_false, mul_zero, min_eq_left (hz _), Finset.sum_const_zero, add_zero]
      exact Finset.sum_nonneg fun c _ => hz c
