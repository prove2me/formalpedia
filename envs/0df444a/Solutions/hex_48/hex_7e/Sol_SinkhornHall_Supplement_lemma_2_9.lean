-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:01:49.624296+00:00
-- url     : https://prove2.me/submissions/b49f52ce-c851-45b9-a795-20586b01dcd1

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 2.9 (rate of the objective).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 2.9, (2.8), p.9: "For a positive integer ℓ > 0, it
holds D(N_ℓ‖M_ℓ) − D(Ñ*‖M̃*) ≤ D(Ñ*‖(C/R)M_0)/ℓ", where (p.8) "(M̃*, Ñ*)" is "an arbitrary
minimizer … of (2.7)".

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not assumed.
`(M_k, N_k)` is the Sinkhorn sequence (2.6).

**Formalization Note.** `D` is `matKL` in `EReal`; the minimizer is any pair satisfying
`IsMinimizer27` (minimal over all of `R × C`). `(C/R)M_0` is the scalar multiple
`((Σ c)/(Σ r)) • M_0`, and the division by `ℓ` is `EReal` division by the positive integer `ℓ`. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (Mt Nt : Matrix ι κ ℝ) (hmin : IsMinimizer27 A r c Mt Nt) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    matKL (sinkhornN A r c ℓ) (sinkhornM A r c ℓ) - matKL Nt Mt ≤
      matKL Nt (((∑ j, c j) / (∑ i, r i)) • sinkhornM A r c 0) / (ℓ : EReal) := by
        classical
        by_cases hι : Nonempty ι
        swap
        · have : IsEmpty ι := not_nonempty_iff.mp hι
          have h0 : ∀ P Q : Matrix ι κ ℝ, matKL P Q = 0 := by
            intro P Q
            simp [matKL, SinkhornHall.klDiv]
          rw [h0, h0, h0]
          simp
        obtain ⟨i0⟩ := hι
        obtain ⟨j0, -⟩ := hrow i0
        have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) ⟨i0, Finset.mem_univ _⟩
        have hC : 0 < ∑ j, c j := Finset.sum_pos (fun j _ => hc j) ⟨j0, Finset.mem_univ _⟩
        -- the real divergence
        set F : Matrix ι κ ℝ → Matrix ι κ ℝ → ℝ :=
          fun P Q => ∑ i, ∑ j, P i j * Real.log (P i j / Q i j) with hF
        have conv : ∀ P Q : Matrix ι κ ℝ, (¬ ∃ p : ι × κ, Q p.1 p.2 = 0 ∧ 0 < P p.1 p.2) →
            matKL P Q = ((F P Q : ℝ) : EReal) := by
          intro P Q h
          simp only [matKL, SinkhornHall.klDiv, if_neg h, hF]
          congr 1
          exact Fintype.sum_prod_type' (fun i j => P i j * Real.log (P i j / Q i j))
        -- key elementary inequality
        have L1 : ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → 0 < t → (0 < a → 0 < b) →
            a * Real.log t + a - t * b ≤ a * Real.log (a / b) := by
          intro a b t ha hb ht hab
          rcases ha.eq_or_lt with h | h
          · subst h; simp; positivity
          · have hb' := hab h
            have h1 := Real.log_le_sub_one_of_pos (show 0 < t * b / a by positivity)
            rw [Real.log_div (by positivity) h.ne', Real.log_mul ht.ne' hb'.ne'] at h1
            rw [Real.log_div h.ne' hb'.ne']
            have h2 : a * (t * b / a - 1) = t * b - a := by field_simp
            nlinarith [mul_le_mul_of_nonneg_left h1 h.le]
        -- support predicate
        have rowGood : ∀ X : Matrix ι κ ℝ, (∀ i j, 0 < A i j → 0 < X i j) →
            (∀ i j, ¬ 0 < A i j → X i j = 0) →
            (∀ i j, 0 < A i j → 0 < rowNormMat r X i j) ∧
            (∀ i j, ¬ 0 < A i j → rowNormMat r X i j = 0) ∧ (∀ i, 0 < ∑ j, X i j) := by
          intro X h1 h2
          have hnn : ∀ i j, 0 ≤ X i j := by
            intro i j; by_cases h : 0 < A i j
            · exact (h1 i j h).le
            · exact (h2 i j h).ge
          have hs : ∀ i, 0 < ∑ j, X i j := by
            intro i
            obtain ⟨j, hj⟩ := hrow i
            exact lt_of_lt_of_le (h1 i j hj)
              (Finset.single_le_sum (fun j _ => hnn i j) (Finset.mem_univ j))
          refine ⟨fun i j h => ?_, fun i j h => ?_, hs⟩
          · simp only [rowNormMat]; have := hs i; have := h1 i j h; have := hr i; positivity
          · simp only [rowNormMat, h2 i j h, mul_zero]
        have colGood : ∀ X : Matrix ι κ ℝ, (∀ i j, 0 < A i j → 0 < X i j) →
            (∀ i j, ¬ 0 < A i j → X i j = 0) →
            (∀ i j, 0 < A i j → 0 < colNormMat c X i j) ∧
            (∀ i j, ¬ 0 < A i j → colNormMat c X i j = 0) ∧ (∀ j, 0 < ∑ i, X i j) := by
          intro X h1 h2
          have hnn : ∀ i j, 0 ≤ X i j := by
            intro i j; by_cases h : 0 < A i j
            · exact (h1 i j h).le
            · exact (h2 i j h).ge
          have hs : ∀ j, 0 < ∑ i, X i j := by
            intro j
            obtain ⟨i, hi⟩ := hcol j
            exact lt_of_lt_of_le (h1 i j hi)
              (Finset.single_le_sum (fun i _ => hnn i j) (Finset.mem_univ i))
          refine ⟨fun i j h => ?_, fun i j h => ?_, hs⟩
          · simp only [colNormMat]; have := hs j; have := h1 i j h; have := hc j; positivity
          · simp only [colNormMat, h2 i j h, mul_zero]
        have hgood : ∀ k, ((∀ i j, 0 < A i j → 0 < sinkhornN A r c k i j) ∧
            (∀ i j, ¬ 0 < A i j → sinkhornN A r c k i j = 0)) ∧
            ((∀ i j, 0 < A i j → 0 < sinkhornM A r c k i j) ∧
            (∀ i j, ¬ 0 < A i j → sinkhornM A r c k i j = 0)) ∧
            (∀ i, 0 < ∑ j, sinkhornN A r c k i j) ∧ (∀ j, 0 < ∑ i, sinkhornM A r c k i j) := by
          have step : ∀ X : Matrix ι κ ℝ, (∀ i j, 0 < A i j → 0 < X i j) →
              (∀ i j, ¬ 0 < A i j → X i j = 0) →
              ((∀ i j, 0 < A i j → 0 < rowNormMat r X i j) ∧
              (∀ i j, ¬ 0 < A i j → rowNormMat r X i j = 0)) ∧ (∀ i, 0 < ∑ j, X i j) ∧
              (∀ j, 0 < ∑ i, rowNormMat r X i j) := by
            intro X h1 h2
            obtain ⟨g1, g2, g3⟩ := rowGood X h1 h2
            exact ⟨⟨g1, g2⟩, g3, (colGood _ g1 g2).2.2⟩
          intro k
          induction k with
          | zero =>
            have hA1 : ∀ i j, 0 < A i j → 0 < A i j := fun _ _ h => h
            have hA2 : ∀ i j, ¬ 0 < A i j → A i j = 0 := fun i j h => le_antisymm (not_lt.mp h) (hA i j)
            obtain ⟨g1, g2, -⟩ := colGood A hA1 hA2
            obtain ⟨g3, g4, g5⟩ := step _ g1 g2
            exact ⟨⟨g1, g2⟩, g3, g4, g5⟩
          | succ k ih =>
            obtain ⟨-, ⟨g1, g2⟩, -, -⟩ := ih
            obtain ⟨g3, g4, -⟩ := colGood _ g1 g2
            obtain ⟨g5, g6, g7⟩ := step _ g3 g4
            exact ⟨⟨g3, g4⟩, g5, g6, g7⟩
        have hcolsum : ∀ k j, ∑ i, sinkhornN A r c k i j = c j := by
          have gen : ∀ X : Matrix ι κ ℝ, (∀ j, 0 < ∑ i, X i j) → ∀ j, ∑ i, colNormMat c X i j = c j := by
            intro X hX j
            simp only [colNormMat, ← Finset.mul_sum]
            field_simp [(hX j).ne']
          intro k
          cases k with
          | zero =>
            apply gen
            intro j; obtain ⟨i, hi⟩ := hcol j
            exact lt_of_lt_of_le hi (Finset.single_le_sum (fun i _ => hA i j) (Finset.mem_univ i))
          | succ k => exact gen _ (hgood k).2.2.2
        have hrowsum : ∀ k i, ∑ j, sinkhornM A r c k i j = r i := by
          intro k i
          simp only [sinkhornM, rowNormMat, ← Finset.mul_sum]
          field_simp [((hgood k).2.2.1 i).ne']
        -- three-point identity
        have T3 : ∀ P : Matrix ι κ ℝ, (∀ i j, ¬ 0 < A i j → P i j = 0) → (∀ j, ∑ i, P i j = c j) →
            ∀ k, F P (sinkhornM A r c k) = F P (sinkhornN A r c (k+1)) +
              F (sinkhornN A r c (k+1)) (sinkhornM A r c k) := by
          intro P hP hPc k
          have hq := (hgood k).2.2.2
          have hN1 : ∀ i j, sinkhornN A r c (k+1) i j =
              c j / (∑ i', sinkhornM A r c k i' j) * sinkhornM A r c k i j := fun _ _ => rfl
          have e1 : ∀ i j, P i j * Real.log (P i j / sinkhornM A r c k i j) =
              P i j * Real.log (P i j / sinkhornN A r c (k+1) i j) +
              P i j * Real.log (c j / (∑ i', sinkhornM A r c k i' j)) := by
            intro i j
            by_cases hij : 0 < A i j
            · have hM := (hgood k).2.1.1 i j hij
              have hqj := hq j
              have hcj := hc j
              by_cases hp : P i j = 0
              · simp [hp]
              · rw [hN1, Real.log_div hp hM.ne', Real.log_div hp (by positivity),
                  Real.log_mul (by positivity) hM.ne']
                ring
            · simp [hP i j hij]
          have e2 : ∀ i j, sinkhornN A r c (k+1) i j *
              Real.log (sinkhornN A r c (k+1) i j / sinkhornM A r c k i j) =
              sinkhornN A r c (k+1) i j * Real.log (c j / (∑ i', sinkhornM A r c k i' j)) := by
            intro i j
            by_cases hij : 0 < A i j
            · have hM := (hgood k).2.1.1 i j hij
              rw [hN1 i j, mul_div_cancel_right₀ _ hM.ne']
            · simp [(hgood (k+1)).1.2 i j hij]
          have s1 : ∀ X : Matrix ι κ ℝ, (∀ j, ∑ i, X i j = c j) →
              ∑ i, ∑ j, X i j * Real.log (c j / (∑ i', sinkhornM A r c k i' j)) =
              ∑ j, c j * Real.log (c j / (∑ i', sinkhornM A r c k i' j)) := by
            intro X hX
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_mul, hX j]
          calc F P (sinkhornM A r c k)
              = ∑ i, ∑ j, (P i j * Real.log (P i j / sinkhornN A r c (k+1) i j) +
                P i j * Real.log (c j / (∑ i', sinkhornM A r c k i' j))) := by simp only [hF, e1]
            _ = F P (sinkhornN A r c (k+1)) + ∑ i, ∑ j,
                P i j * Real.log (c j / (∑ i', sinkhornM A r c k i' j)) := by
                simp only [hF, Finset.sum_add_distrib]
            _ = _ := by
                rw [s1 P hPc]; simp only [hF, e2]; rw [s1 _ (hcolsum (k+1))]
        -- four-point inequality
        have T4 : ∀ P : Matrix ι κ ℝ, (∀ i j, ¬ 0 < A i j → P i j = 0) → (∀ i j, 0 ≤ P i j) →
            (∀ j, ∑ i, P i j = c j) → ∀ Q : Matrix ι κ ℝ, (∀ i j, 0 ≤ Q i j) →
            (∀ i, ∑ j, Q i j = r i) → (∀ i j, 0 < P i j → 0 < Q i j) →
            ∀ k, F P (sinkhornM A r c k) ≤ F P (sinkhornN A r c k) + F P Q := by
          intro P hP hP0 hPc Q hQ0 hQr hPQ k
          have hp := (hgood k).2.2.1
          have hM : ∀ i j, sinkhornM A r c k i j =
              r i / (∑ j', sinkhornN A r c k i j') * sinkhornN A r c k i j := fun _ _ => rfl
          have e1 : ∀ i j, P i j * Real.log (P i j / sinkhornM A r c k i j) =
              P i j * Real.log (P i j / sinkhornN A r c k i j) +
              P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) := by
            intro i j
            by_cases hij : 0 < A i j
            · have hN := (hgood k).1.1 i j hij
              have hpi := hp i
              have hri := hr i
              by_cases hpz : P i j = 0
              · simp [hpz]
              · rw [hM, Real.log_div hpz (by positivity), Real.log_div hpz hN.ne',
                  Real.log_mul (by positivity) hN.ne', Real.log_div hri.ne' hpi.ne',
                  Real.log_div hpi.ne' hri.ne']
                ring
            · simp [hP i j hij]
          have hPP : ∑ i, ∑ j, P i j = ∑ j, c j := by
            rw [Finset.sum_comm (f := fun i j => P i j)]; exact Finset.sum_congr rfl (fun j _ => hPc j)
          have hpp : ∑ i, ∑ j', sinkhornN A r c k i j' = ∑ j, c j := by
            rw [Finset.sum_comm (f := fun i j => sinkhornN A r c k i j)]; exact Finset.sum_congr rfl (fun j _ => hcolsum k j)
          have hsum : ∑ i, ∑ j, (P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) + P i j -
              (∑ j', sinkhornN A r c k i j') / r i * Q i j) =
              ∑ i, ∑ j, P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) := by
            have : ∀ i, ∑ j, (P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) + P i j -
                (∑ j', sinkhornN A r c k i j') / r i * Q i j) =
                ∑ j, P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) +
                (∑ j, P i j - ∑ j', sinkhornN A r c k i j') := by
              intro i
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hQr i,
                div_mul_cancel₀ _ (hr i).ne']
              ring
            rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
              hPP, hpp]
            ring
          have hle : ∑ i, ∑ j, P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) ≤ F P Q := by
            rw [← hsum]
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            have hpi := hp i
            have hri := hr i
            exact L1 _ _ _ (hP0 i j) (hQ0 i j) (by positivity) (hPQ i j)
          calc F P (sinkhornM A r c k)
              = F P (sinkhornN A r c k) +
                ∑ i, ∑ j, P i j * Real.log ((∑ j', sinkhornN A r c k i j') / r i) := by
                simp only [hF, e1, Finset.sum_add_distrib]
            _ ≤ _ := by linarith
        have Gibbs : ∀ P Q : Matrix ι κ ℝ, (∀ i j, 0 ≤ P i j) → (∀ i j, 0 ≤ Q i j) →
            (∀ i j, 0 < P i j → 0 < Q i j) → ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j → 0 ≤ F P Q := by
          intro P Q hP hQ hPQ hs
          have h : ∀ i j, P i j - Q i j ≤ P i j * Real.log (P i j / Q i j) := by
            intro i j
            have := L1 (P i j) (Q i j) 1 (hP i j) (hQ i j) one_pos (hPQ i j)
            simpa using this
          calc (0:ℝ) = ∑ i, ∑ j, P i j - ∑ i, ∑ j, Q i j := by rw [hs]; ring
            _ = ∑ i, ∑ j, (P i j - Q i j) := by simp only [Finset.sum_sub_distrib]
            _ ≤ F P Q := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
        have LB : ∀ P Q : Matrix ι κ ℝ, (∀ i j, 0 ≤ P i j) → (∀ i j, 0 ≤ Q i j) →
            (∀ i j, 0 < P i j → 0 < Q i j) → ∑ i, ∑ j, P i j = ∑ j, c j →
            ∑ i, ∑ j, Q i j = ∑ i, r i →
            (∑ j, c j) * Real.log ((∑ j, c j) / (∑ i, r i)) ≤ F P Q := by
          intro P Q hP hQ hPQ hPs hQs
          set t := (∑ j, c j) / (∑ i, r i) with ht
          have htpos : 0 < t := div_pos hC hR
          have h : ∀ i j, P i j * Real.log t + P i j - t * Q i j ≤ P i j * Real.log (P i j / Q i j) :=
            fun i j => L1 (P i j) (Q i j) t (hP i j) (hQ i j) htpos (hPQ i j)
          have e : ∀ i, ∑ j, (P i j * Real.log t + P i j - t * Q i j) =
              (∑ j, P i j) * Real.log t + ∑ j, P i j - t * ∑ j, Q i j := by
            intro i; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          have e2 : ∑ i, ∑ j, (P i j * Real.log t + P i j - t * Q i j) =
              (∑ j, c j) * Real.log t := by
            rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.mul_sum, hPs, hQs, ht]
            field_simp
            ring
          rw [← e2]
          exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
        have Fself : ∀ P : Matrix ι κ ℝ, F P P = 0 := by
          intro P
          simp only [hF]
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          by_cases h : P i j = 0
          · simp [h]
          · rw [div_self h, Real.log_one, mul_zero]
        have Fscale : ∀ P : Matrix ι κ ℝ, (∀ i j, ¬ 0 < A i j → P i j = 0) →
            ∑ i, ∑ j, P i j = ∑ j, c j → ∀ t : ℝ, 0 < t →
            F P (t • sinkhornM A r c 0) = F P (sinkhornM A r c 0) - (∑ j, c j) * Real.log t := by
          intro P hP hPs t ht
          have e : ∀ i j, P i j * Real.log (P i j / (t • sinkhornM A r c 0) i j) =
              P i j * Real.log (P i j / sinkhornM A r c 0 i j) - P i j * Real.log t := by
            intro i j
            rw [Matrix.smul_apply, smul_eq_mul]
            by_cases hij : 0 < A i j
            · have hM := (hgood 0).2.1.1 i j hij
              by_cases hp : P i j = 0
              · simp [hp]
              · rw [Real.log_div hp (by positivity), Real.log_div hp hM.ne', Real.log_mul ht.ne' hM.ne']
                ring
            · simp [hP i j hij]
          simp only [hF, e, Finset.sum_sub_distrib, ← Finset.sum_mul, hPs]
        -- properties of the minimizer
        obtain ⟨⟨⟨hMz, hMnn⟩, hMr⟩, ⟨⟨hNz, hNnn⟩, hNc⟩, -⟩ := hmin
        have hNtS : ∀ i j, ¬ 0 < A i j → Nt i j = 0 :=
          fun i j h => hNz i j (le_antisymm (not_lt.mp h) (hA i j))
        have hNt0 : ∀ i j, 0 ≤ Nt i j := by
          intro i j; by_cases h : 0 < A i j
          · exact hNnn i j h
          · exact (hNtS i j h).ge
        have hMt0 : ∀ i j, 0 ≤ Mt i j := by
          intro i j; by_cases h : 0 < A i j
          · exact hMnn i j h
          · exact (hMz i j (le_antisymm (not_lt.mp h) (hA i j))).ge
        have hSN0 : ∀ k i j, 0 ≤ sinkhornN A r c k i j := by
          intro k i j; by_cases h : 0 < A i j
          · exact ((hgood k).1.1 i j h).le
          · exact ((hgood k).1.2 i j h).ge
        have hSM0 : ∀ k i j, 0 ≤ sinkhornM A r c k i j := by
          intro k i j; by_cases h : 0 < A i j
          · exact ((hgood k).2.1.1 i j h).le
          · exact ((hgood k).2.1.2 i j h).ge
        have hNNM : ∀ k k' i j, 0 < sinkhornN A r c k i j → 0 < sinkhornM A r c k' i j := by
          intro k k' i j h
          by_cases hij : 0 < A i j
          · exact (hgood k').2.1.1 i j hij
          · rw [(hgood k).1.2 i j hij] at h; exact absurd h (lt_irrefl _)
        have hNtM : ∀ k i j, 0 < Nt i j → 0 < sinkhornM A r c k i j := by
          intro k i j h
          by_cases hij : 0 < A i j
          · exact (hgood k).2.1.1 i j hij
          · rw [hNtS i j hij] at h; exact absurd h (lt_irrefl _)
        have hNNN : ∀ k k' i j, 0 < sinkhornN A r c k i j → 0 < sinkhornN A r c k' i j := by
          intro k k' i j h
          by_cases hij : 0 < A i j
          · exact (hgood k').1.1 i j hij
          · rw [(hgood k).1.2 i j hij] at h; exact absurd h (lt_irrefl _)
        have hNtot : ∀ k, ∑ i, ∑ j, sinkhornN A r c k i j = ∑ j, c j := by
          intro k
          rw [Finset.sum_comm (f := fun i j => sinkhornN A r c k i j)]
          exact Finset.sum_congr rfl (fun j _ => hcolsum k j)
        have hNttot : ∑ i, ∑ j, Nt i j = ∑ j, c j := by
          rw [Finset.sum_comm (f := fun i j => Nt i j)]
          exact Finset.sum_congr rfl (fun j _ => hNc j)
        have hMtot : ∀ k, ∑ i, ∑ j, sinkhornM A r c k i j = ∑ i, r i :=
          fun k => Finset.sum_congr rfl (fun i _ => hrowsum k i)
        set t := (∑ j, c j) / (∑ i, r i) with ht
        have htpos : 0 < t := div_pos hC hR
        have c1 : matKL (sinkhornN A r c ℓ) (sinkhornM A r c ℓ) =
            ((F (sinkhornN A r c ℓ) (sinkhornM A r c ℓ) : ℝ) : EReal) := by
          apply conv
          rintro ⟨⟨i, j⟩, h1, h2⟩
          exact (hNNM ℓ ℓ i j h2).ne' h1
        have c2 : matKL Nt (t • sinkhornM A r c 0) = ((F Nt (t • sinkhornM A r c 0) : ℝ) : EReal) := by
          apply conv
          rintro ⟨⟨i, j⟩, h1, h2⟩
          simp only [Matrix.smul_apply, smul_eq_mul] at h1
          exact (mul_pos htpos (hNtM 0 i j h2)).ne' h1
        by_cases hD : matKL Nt Mt = ⊤
        · rw [hD, c1, EReal.sub_top]; exact bot_le
        have hcond : ¬ ∃ p : ι × κ, Mt p.1 p.2 = 0 ∧ 0 < Nt p.1 p.2 := by
          intro h; apply hD
          unfold matKL SinkhornHall.klDiv
          rw [if_pos h]
        have hNM : ∀ i j, 0 < Nt i j → 0 < Mt i j :=
          fun i j h => lt_of_le_of_ne (hMt0 i j) (fun e => hcond ⟨(i, j), e.symm, h⟩)
        rw [c1, c2, conv _ _ hcond]
        have five : ∀ k, F (sinkhornN A r c (k+1)) (sinkhornM A r c k) +
            F Nt (sinkhornM A r c (k+1)) ≤ F Nt Mt + F Nt (sinkhornM A r c k) := by
          intro k
          have h1 := T4 Nt hNtS hNt0 hNc Mt hMt0 hMr hNM (k+1)
          have h2 := T3 Nt hNtS hNc k
          linarith
        have mono1 : ∀ k, F (sinkhornN A r c (k+1)) (sinkhornM A r c (k+1)) ≤
            F (sinkhornN A r c (k+1)) (sinkhornM A r c k) := by
          intro k
          have h1 := T4 (sinkhornN A r c (k+1)) (hgood (k+1)).1.2 (hSN0 (k+1)) (hcolsum (k+1))
            (sinkhornM A r c k) (hSM0 k) (hrowsum k) (hNNM (k+1) k) (k+1)
          rw [Fself] at h1
          linarith
        have mono2 : ∀ k, F (sinkhornN A r c (k+1)) (sinkhornM A r c k) ≤
            F (sinkhornN A r c k) (sinkhornM A r c k) := by
          intro k
          have h1 := T3 (sinkhornN A r c k) (hgood k).1.2 (hcolsum k) k
          have h2 := Gibbs (sinkhornN A r c k) (sinkhornN A r c (k+1)) (hSN0 k) (hSN0 (k+1))
            (hNNN k (k+1)) (by rw [hNtot, hNtot])
          linarith
        have ind : ∀ n : ℕ, (n : ℝ) * (F (sinkhornN A r c n) (sinkhornM A r c n) - F Nt Mt) ≤
            F Nt (sinkhornM A r c 0) - F Nt (sinkhornM A r c n) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have h5 := five n
            have h1 := mono1 n
            have h2 := mono2 n
            have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
            have h3 := mul_le_mul_of_nonneg_left (show F (sinkhornN A r c (n+1)) (sinkhornM A r c (n+1))
              - F Nt Mt ≤ F (sinkhornN A r c n) (sinkhornM A r c n) - F Nt Mt by linarith) hn
            push_cast
            nlinarith
        have hlb := LB Nt (sinkhornM A r c ℓ) hNt0 (hSM0 ℓ) (hNtM ℓ) hNttot (hMtot ℓ)
        have hsc := Fscale Nt hNtS hNttot t htpos
        have hind := ind ℓ
        rw [← EReal.coe_sub, ← EReal.coe_coe_eq_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff,
          le_div_iff₀ (by exact_mod_cast hℓ)]
        nlinarith
