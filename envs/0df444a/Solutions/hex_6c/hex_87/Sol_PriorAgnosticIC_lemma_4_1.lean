-- Prove2me | solution 1 for PriorAgnosticIC.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:23.474754+00:00
-- url     : https://prove2.me/submissions/d543520c-6613-4bee-a590-f2d6acc4fc62

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41


set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory PriorAgnosticIC

private lemma drift {A : Type*} {T : ℕ} {μ : Fin T → A → ℝ} {ρ : ℝ}
    (h : IsRhoSlow μ ρ) (a : A) (t s : Fin T) :
    |μ s a - μ t a| ≤ ρ * |(t.val : ℝ) - s.val| := by
  suffices step : ∀ i j : Fin T, i ≤ j → |μ j a - μ i a| ≤ ρ * (j.val - (i.val : ℝ)) by
    rcases le_total t s with hle | hle
    · rw [abs_sub_comm (t.val : ℝ), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle : (t.val : ℝ) ≤ s.val))]
      exact step t s hle
    · rw [abs_sub_comm (μ s a), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle : (s.val : ℝ) ≤ t.val))]
      exact step s t hle
  obtain _ | T := T
  · exact Fin.elim0 t
  intro i j hij
  induction j using Fin.induction with
  | zero => obtain rfl := le_antisymm hij (Fin.zero_le _); simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hij
    · simp
    have hj := ih (show i.val ≤ j.val from Nat.le_of_lt_succ hij)
    have ha := h j.castSucc j.succ rfl a
    refine (abs_sub_le _ (μ j.castSucc a) _).trans ((add_le_add ha hj).trans ?_)
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem solution {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (ρ : ℝ)
    (μ : Fin T → A → ℝ) (hμ : ∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) (hslow : IsRhoSlow μ ρ)
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (a b : A) (hab : a ≠ b) (t : Fin T) :
    gap D μ a ≤ ((μ t a - μ t b + 2 * ρ * psiD D t : ℝ) : WithTop ℝ) := by
  unfold gap
  refine (Finset.inf_le (f := fun c => ((∑ s, D s * (μ s a - μ s c) : ℝ) : WithTop ℝ))
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).trans (WithTop.coe_le_coe.mpr ?_)
  calc
    _ ≤ ∑ s, D s * (μ t a - μ t b + 2 * ρ * |(t.val : ℝ) - s.val|) := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hD.1 s)
      linarith [(abs_le.mp (drift hslow a t s)).2, (abs_le.mp (drift hslow b t s)).1]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD.2, one_mul, psiD]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring
