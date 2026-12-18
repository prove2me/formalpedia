-- Prove2me | solution 1 for LaborFisherCE.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:53:55.454487+00:00
-- url     : https://prove2.me/submissions/441fe698-ea42-4e4f-b826-3298c83488ca

import Theorems.hex_27.hex_f6.Thm_LaborFisherCE_proposition_2
import Definitions.hex_50.hex_b3.Def_LaborFisherCE_MBBGraph

open LaborFisherCE Finset
private lemma swap_bundle {k : ℕ} (p z : Fin k → ℝ) (hz : z ∈ orthant k)
    (hp : ∀ t, 0 < p t) (l r : Fin k) :
    ∃ w ∈ orthant k, cost p w = cost p z ∧ ∀ a : Fin k → ℝ,
      linFun a w = linFun a z + (p l * z l) * (a r / p r - a l / p l) := by
  classical
  let w := fun t => (z t - if t = l then z l else 0) + if t = r then p l * z l / p r else 0
  have hw : w ∈ orthant k := by
    intro t
    apply add_nonneg
    · split_ifs with h
      · simp [h]
      · simpa using hz t
    · split_ifs <;> first | positivity | exact div_nonneg (mul_nonneg (hp l).le (hz l)) (hp r).le
  have hf (a : Fin k → ℝ) :
      linFun a w = linFun a z + (p l * z l) * (a r / p r - a l / p l) := by
    simp [linFun,w,mul_add,mul_sub,mul_ite,sum_add_distrib,sum_sub_distrib]
    field_simp [ne_of_gt (hp l),ne_of_gt (hp r)]
    <;> ring
  refine ⟨w,hw,?_,hf⟩
  simpa [div_self (hp l).ne', div_self (hp r).ne', linFun, cost] using hf p

theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (hCE : M.IsCE p x y) :
    (∀ i ℓ, 0 < x i ℓ → IsMBB M.v p i ℓ) ∧ ∀ j ℓ, 0 < y j ℓ → IsMPB M.c p ℓ j := by
  have hp := (proposition_2 M hM hA p x y hCE).1
  obtain ⟨_,hx,hy,_⟩ := hCE
  constructor
  · intro i l h r
    obtain ⟨w,hw,hc,hu⟩ := swap_bundle p (x i) (hx i).1.1 hp l r
    have hi : linFun (M.v i) w ≤ linFun (M.v i) (x i) := (hx i).2 w ⟨hw,hc ▸ (hx i).1.2⟩
    rw [hu] at hi
    by_contra! hn
    linarith [mul_pos (mul_pos (hp l) h) (sub_pos.mpr hn)]
  · intro j l h r
    obtain ⟨w,hw,hc,hu⟩ := swap_bundle p (y j) (hy j).1.1 hp l r
    have hj : linFun (M.c j) (y j) ≤ linFun (M.c j) w := (hy j).2 w ⟨hw,hc ▸ (hy j).1.2⟩
    rw [hu] at hj
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg (mul_pos (hp l) h) (sub_neg.mpr hn)]
