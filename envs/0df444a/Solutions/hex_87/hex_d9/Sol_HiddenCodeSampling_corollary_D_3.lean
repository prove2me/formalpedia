-- Prove2me | solution 1 for HiddenCodeSampling.corollary_D_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T07:43:13.360464+00:00
-- url     : https://prove2.me/submissions/93271178-1b2b-4af3-b9a5-207470534998
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing
import Theorems.hex_84.hex_60.Thm_HiddenCodeSampling_lemma_D_2

open HiddenCodeSampling

private theorem split_answer {V A J : Type} [Fintype V] [DecidableEq V] [Fintype A] [Fintype J]
    (Q : Finset V) (a : V → A) (E : (V → A) → Prop) (Y : (V → A) → J) :
    condAvg Q a (fun f => ind (E f)) =
      ∑ j, condAvg Q a (fun f => ind (E f ∧ Y f = j)) := by
  classical
  unfold condAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  by_cases h : E f
  · simp [ind, h, eq_comm]
  · simp [ind, h]

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Q : Finset (RawVec k m)) (a : BoolOracle k m), Q.card ≤ q →
          ∀ (s : Fin m → ZMod 2) (ℓ : Fin k → ZMod 2),
            |condAvg Q a (fun f => ind (Dec f s = ℓ)) - 1 / (2 : ℝ) ^ k|
              ≤ C * ((q : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ (k + m)) := by
  classical
  obtain ⟨C, hC⟩ := HiddenCodeSampling.lemma_D_2 k hk
  refine ⟨(2 : ℝ)^k * C, ?_⟩
  intro m hm T Dec hDec q Q a hQ s l
  let j : Fin m := ⟨0, by omega⟩
  let t : Fin m → ZMod 2 := Function.update s j (s j + 1)
  have hst : s ≠ t := by
    intro h
    have h' := congrFun h j
    simp [t] at h'
  let R : ℝ := (2 : ℝ)^k
  let B : ℝ := ((q : ℝ)+1) / Real.sqrt ((2 : ℝ)^(k+m))
  let P := fun u : Fin k → ZMod 2 => condAvg Q a (fun f => ind (Dec f s = l ∧ Dec f t = u))
  have single : condAvg Q a (fun f => ind (Dec f s = l)) = ∑ u, P u :=
    split_answer Q a _ _
  have hj : (Fintype.card (Fin k → ZMod 2) : ℝ) = R := by simp [R, ZMod.card]
  have hr : R ≠ 0 := by dsimp [R]; positivity
  have hu : (∑ _ : Fin k → ZMod 2, 1 / R ^ 2) = 1/R := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hj]
    field_simp <;> ring
  calc
    _ = |∑ u, (P u - 1/R^2)| := by rw [Finset.sum_sub_distrib, hu, single]
    _ ≤ ∑ u, |P u - 1/R^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k → ZMod 2, (C * B) := by
      apply Finset.sum_le_sum
      intro u _
      simpa [P, R, B, mul_div_assoc] using hC m hm T Dec hDec q Q a hQ s t hst l u
    _ = _ := by simp [B, hj, R, ZMod.card]; ring
