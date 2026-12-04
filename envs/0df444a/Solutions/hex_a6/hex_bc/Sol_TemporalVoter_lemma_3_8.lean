-- Prove2me | solution 1 for TemporalVoter.lemma_3_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:39:30.185562+00:00
-- url     : https://prove2.me/submissions/79a55169-e3b3-4be7-8bc2-5543ce9ff518
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Theorems.hex_83.hex_5c.Thm_TemporalVoter_corollary_3_6
import Theorems.hex_ee.hex_0b.Thm_TemporalVoter_lemma_3_7

open MeasureTheory ProbabilityTheory TemporalVoter

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) (hΔ : ∀ j, 1 ≤ Δ j) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1)
    (hcond : ∀ j, φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j))
    (j tj : ℕ) (h : ℕ → V → Fin 2)
    (hpos : 0 < voterLaw T 2 σ₀ (stoppedHistoryEvent T Δ j tj h)) :
    ∫ ω, (psi T (minoritySet T (ω (stoppingTimes T Δ (j + 1) ω))) - psi T (minoritySet T (h tj)))
        ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] ≤ 0 ∧
      (minoritySet T (h tj) ≠ ∅ → IsStable T σ₀ Δ j tj h →
        ∫ ω, (psi T (minoritySet T (ω (stoppingTimes T Δ (j + 1) ω))) -
            psi T (minoritySet T (h tj))) ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] ≤
          -(T.dmin * φ j / (500 * psi T (minoritySet T (h tj))))) := by
  let s := minoritySet T (h tj)
  let p := psi T s
  let C := T.dmin / (24 * Real.sqrt 6 * p ^ 3)
  let μ := ∫ ω, (∑ t ∈ Finset.Ico tj (stoppingTimes T Δ (j + 1) ω), T.cut t (minoritySet T (ω t)))
    ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h]
  have hμ : 0 ≤ μ := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hd : 0 ≤ T.dmin := Real.iInf_nonneg fun _ => Nat.cast_nonneg _
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hC : 0 ≤ C := div_nonneg hd (by positivity)
  have hdrift := corollary_3_6 T σ₀ Δ hΔ j tj h hpos
  refine ⟨hdrift.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) hμ), ?_⟩
  intro hs hstable
  have hsum : φ j * T.vol s / 8 ≤ μ := lemma_3_7 T σ₀ Δ φ hΔ hφ hcond j tj h hpos hstable hs
  have hv : 0 < T.vol s := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hl : (T.d v : ℝ) ≤ T.vol s := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv
    have hdv : (1 : ℝ) ≤ T.d v := by exact_mod_cast T.one_le_d v
    linarith
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hv
  have hp_sq : p ^ 2 = T.vol s := Real.sq_sqrt hv.le
  have hsqrt : (0 : ℝ) < Real.sqrt 6 := by positivity
  have hconst : 192 * Real.sqrt 6 ≤ (500 : ℝ) := by
    have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    nlinarith [sq_nonneg (Real.sqrt 6 - 5 / 2)]
  have hcancel : C * (φ j * T.vol s / 8) = T.dmin * φ j / (192 * Real.sqrt 6 * p) := by
    rw [← hp_sq]
    dsimp [C]
    field_simp
    ring
  refine hdrift.trans ?_
  calc
    -C * μ ≤ -C * (φ j * T.vol s / 8) := mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hC)
    _ = -(T.dmin * φ j / (192 * Real.sqrt 6 * p)) := by rw [neg_mul, hcancel]
    _ ≤ -(T.dmin * φ j / (500 * p)) := by
      exact neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hd (hφ j).1)
        (by positivity) (mul_le_mul_of_nonneg_right hconst hp))
