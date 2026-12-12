-- Prove2me | solution 1 for ExPostPrivacy.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:01.602088+00:00
-- url     : https://prove2.me/submissions/9256bbe6-1d52-4a2b-b708-007b28484361
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_19.hex_27.Thm_ExPostPrivacy_lemma_4_1
import Theorems.hex_17.hex_bd.Thm_ExPostPrivacy_likelihood
import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

private theorem projection {d : ℕ} (h z : Vec d) (t D : ℝ) (ht : 0 < t)
    (hD : Real.sqrt (square h) ≤ D) :
    driftLoss t h z ≤ D^2 / (2*t) + D/t * max (along h z) 0 := by
  have hn : 0 ≤ square h := by unfold square; positivity
  have hs : square h ≤ D^2 := by
    calc
      _ = Real.sqrt (square h) ^ 2 := (Real.sq_sqrt hn).symm
      _ ≤ _ := by gcongr
  have hp : (∑ i, h i * z i) = Real.sqrt (square h) * along h z := by
    by_cases h0 : square h = 0
    · have hz : ∀ i, h i = 0 := by
        intro i
        have hi : h i ^ 2 ≤ square h :=
          Finset.single_le_sum (f := fun j => h j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [h0] at hi
        nlinarith
      simp [hz, h0]
    · exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h0))).ne').symm
  unfold driftLoss
  rw [hp, mul_div_right_comm]
  apply add_le_add
  · exact div_le_div_of_nonneg_right hs (by positivity)
  · calc
      _ ≤ Real.sqrt (square h) / t * max (along h z) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD ht.le) (le_max_right _ _)

theorem solution {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) (Δ : ℝ) (hΔ : Real.sqrt (square (a-b)) ≤ Δ) :
    let P := s.law μ a
    let Q := s.law μ b
    Reduces P Q ∧
    ∀ᵐ y ∂P, let t := g.t y.1
             let z := y.2 y.1 - a
             logRatio P Q y = driftLoss t (a-b) z ∧
             logRatio P Q y ≤ Δ^2 / (2*t) + Δ / t * max (along (a-b) z) 0 := by
  refine ⟨lemma_4_1 g μ hm s a b, ?_⟩
  filter_upwards [(likelihood g μ hm s a b).2] with y hy
  dsimp only
  unfold logRatio
  rw [hy, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact ⟨rfl, projection _ _ _ _ (g.pos _) hΔ⟩
