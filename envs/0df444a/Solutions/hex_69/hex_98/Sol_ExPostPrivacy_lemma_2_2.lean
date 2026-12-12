-- Prove2me | solution 1 for ExPostPrivacy.lemma_2_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:34:58.831844+00:00
-- url     : https://prove2.me/submissions/58f099b6-1e3b-4996-b199-8c0f24ee0f40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b3.hex_cc.Thm_ExPostPrivacy_renyi_gaussian_shift
import Theorems.hex_da.hex_5d.Thm_ExPostPrivacy_renyi_pi
open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp ExPostPrivacy

private theorem product_bound {d : ℕ} (x y : Vec d)
    (ρ D a : ℝ) (hr : 0 < ρ) (ha : 1 < a) (hs : square (x-y) ≤ D^2) :
    renyiDiv a (Measure.pi fun i => gaussianReal (x i) (Real.toNNReal (1/ρ)))
      (Measure.pi fun i => gaussianReal (y i) (Real.toNNReal (1/ρ))) ≤
        ((D^2 * ρ / 2 * a : ℝ) : EReal) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  apply le_trans (renyi_pi a ha _ _ (fun i => a * (x i - y i)^2 / (2*(1/ρ))) ?_)
  · apply EReal.coe_le_coe
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change a * square (x-y) / (2*(1/ρ)) ≤ _
    calc
      _ = square (x-y) * ρ / 2 * a := by field_simp
      _ ≤ _ := by gcongr
  · exact fun i => (renyi_gaussian_shift a (x i) (y i) (1/ρ) ha (by positivity)).le

theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (ρ D : ℝ) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D ^ 2) :
    let M := fun x => Measure.pi fun i : Fin d => gaussianReal (f x i) (Real.toNNReal (1 / ρ))
    ∀ x x', adj x x' → PairZ (M x) (M x') (D ^ 2 * ρ / 2) := by

  intro M x x' hx a ha
  have he : square (f x' - f x) = square (f x - f x') := by
    unfold square
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  exact ⟨product_bound _ _ _ _ _ hρ ha (hf x x' hx),
    product_bound _ _ _ _ _ hρ ha (he.trans_le (hf x x' hx))⟩
