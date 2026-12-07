-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_2_13
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:02:55.797799+00:00
-- url     : https://prove2.me/submissions/29549b4f-1f1f-4304-ae95-4723214a2640

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 2.13 (rate of the row marginals).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 2.13, p.10: "For a positive integer ℓ, it holds
(1/(2C)) ‖p(ℓ) − p*‖₁² ≤ D(p(ℓ)‖p*) ≤ D(N*‖(C/R)M_0)/ℓ", where (p.9) "p(k) := N_k1" and
"p* := N*1", `N*` the Sinkhorn limit.

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not assumed.

**Formalization Note.** `p(ℓ)` and `p*` are the row sums of `N_ℓ` and `N*` (p.9 calls them
"column-marginals"). The Sinkhorn limit enters as a hypothesis `N_k → N*` (Theorem 2.10 says the
sequence converges). The left side is a real number cast to `EReal`; `D` is `klDiv` / `matKL`;
the division by `ℓ` is `EReal` division. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (Nstar : Matrix ι κ ℝ) (hN : Tendsto (sinkhornN A r c) atTop (𝓝 Nstar)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((((∑ i, |(∑ j, sinkhornN A r c ℓ i j) - ∑ j, Nstar i j|) ^ 2 / (2 * ∑ j, c j) : ℝ) : EReal)
        ≤ SinkhornHall.klDiv (fun i => ∑ j, sinkhornN A r c ℓ i j) (fun i => ∑ j, Nstar i j)) ∧
      SinkhornHall.klDiv (fun i => ∑ j, sinkhornN A r c ℓ i j) (fun i => ∑ j, Nstar i j) ≤
        matKL Nstar (((∑ j, c j) / (∑ i, r i)) • sinkhornM A r c 0) / (ℓ : EReal) := by
          -- generic log inequalities
          have hwlog : ∀ w t : ℝ, 0 ≤ w → 0 < t → w - w * t⁻¹ ≤ w * Real.log t := by
            intro w t hw ht
            have := Real.one_sub_inv_le_log_of_pos ht
            nlinarith
          have hxlog : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (y = 0 → x = 0) → x - y ≤ x * Real.log (x / y) := by
            intro x y hx hy hxy
            rcases hx.eq_or_lt with h0 | h0
            · subst h0; simp; linarith
            rcases hy.eq_or_lt with h1 | h1
            · exact absurd (hxy h1.symm) h0.ne'
            have := hwlog x (x / y) hx (div_pos h0 h1)
            have e : x * (x / y)⁻¹ = y := by field_simp
            linarith
          -- notation
          obtain ⟨N, hNdef⟩ : ∃ N, N = sinkhornN A r c := ⟨_, rfl⟩
          have hsM : sinkhornM A r c 0 = rowNormMat r (N 0) := by rw [hNdef]; rfl
          rw [hsM, ← hNdef]
          rw [← hNdef] at hN
          have hN0 : ∀ i j, N 0 i j = c j / (∑ i', A i' j) * A i j := by
            intro i j; rw [hNdef]; rfl
          obtain ⟨p, hp⟩ : ∃ p : ℕ → ι → ℝ, ∀ k i, p k i = ∑ j, N k i j := ⟨fun k i => ∑ j, N k i j, fun _ _ => rfl⟩
          obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix ι κ ℝ, ∀ k i j, M k i j = r i / p k i * N k i j :=
            ⟨fun k i j => r i / p k i * N k i j, fun _ _ _ => rfl⟩
          have hM0 : rowNormMat r (N 0) = M 0 := by
            ext i j; rw [hM, hp]; rfl
          rw [hM0]
          obtain ⟨q, hq⟩ : ∃ q : ℕ → κ → ℝ, ∀ k j, q k j = ∑ i, M k i j := ⟨fun k j => ∑ i, M k i j, fun _ _ => rfl⟩
          have hNs : ∀ k i j, N (k+1) i j = c j / q k j * M k i j := by
            intro k i j
            have : N (k+1) = colNormMat c (rowNormMat r (N k)) := by rw [hNdef]; rfl
            rw [this]
            have hMk : rowNormMat r (N k) = M k := by ext i j; rw [hM, hp]; rfl
            rw [hMk]; simp only [colNormMat, hq]
          obtain ⟨ps, hps⟩ : ∃ ps : ι → ℝ, ps = fun i => ∑ j, Nstar i j := ⟨_, rfl⟩
          have hpfun : (fun i => ∑ j, N ℓ i j) = p ℓ := by funext i; rw [hp]
          rw [← hps, hpfun]
          set R := ∑ i, r i with hR
          set C := ∑ j, c j with hC
          -- support facts
          have hgoodpos : ∀ X : Matrix ι κ ℝ, (∀ i j, 0 ≤ X i j ∧ (0 < X i j ↔ 0 < A i j)) →
              (∀ i, 0 < ∑ j, X i j) ∧ (∀ j, 0 < ∑ i, X i j) := by
            intro X hX
            constructor
            · intro i
              obtain ⟨j, hj⟩ := hrow i
              exact lt_of_lt_of_le ((hX i j).2.2 hj)
                (Finset.single_le_sum (fun j' _ => (hX i j').1) (Finset.mem_univ j))
            · intro j
              obtain ⟨i, hi⟩ := hcol j
              exact lt_of_lt_of_le ((hX i j).2.2 hi)
                (Finset.single_le_sum (fun i' _ => (hX i' j).1) (Finset.mem_univ i))
          have hgoodscale : ∀ X : Matrix ι κ ℝ, (∀ i j, 0 ≤ X i j ∧ (0 < X i j ↔ 0 < A i j)) →
              ∀ a : ι → κ → ℝ, (∀ i j, 0 < a i j) →
              ∀ i j, 0 ≤ a i j * X i j ∧ (0 < a i j * X i j ↔ 0 < A i j) := by
            intro X hX a ha i j
            refine ⟨mul_nonneg (ha i j).le (hX i j).1, ?_⟩
            rw [← (hX i j).2]
            exact ⟨fun h => (pos_iff_pos_of_mul_pos h).1 (ha i j), fun h => mul_pos (ha i j) h⟩
          have hstepNM : ∀ k, (∀ i j, 0 ≤ N k i j ∧ (0 < N k i j ↔ 0 < A i j)) →
              (∀ i j, 0 ≤ M k i j ∧ (0 < M k i j ↔ 0 < A i j)) ∧ (∀ i, 0 < p k i) ∧ (∀ j, 0 < q k j) := by
            intro k hk
            have hp' : ∀ i, 0 < p k i := fun i => by rw [hp]; exact (hgoodpos _ hk).1 i
            have hMg : ∀ i j, 0 ≤ M k i j ∧ (0 < M k i j ↔ 0 < A i j) := by
              intro i j
              rw [hM]
              exact hgoodscale _ hk (fun i _ => r i / p k i) (fun i _ => div_pos (hr i) (hp' i)) i j
            refine ⟨hMg, hp', fun j => ?_⟩
            rw [hq]; exact (hgoodpos _ hMg).2 j
          have hNgood : ∀ k, ∀ i j, 0 ≤ N k i j ∧ (0 < N k i j ↔ 0 < A i j) := by
            intro k
            induction k with
            | zero =>
              intro i j
              rw [hN0]
              have hA' : ∀ i j, 0 ≤ A i j ∧ (0 < A i j ↔ 0 < A i j) := fun i j => ⟨hA i j, Iff.rfl⟩
              exact hgoodscale A hA' (fun _ j => c j / ∑ i', A i' j)
                (fun _ j => div_pos (hc j) ((hgoodpos A hA').2 j)) i j
            | succ k ih =>
              intro i j
              obtain ⟨hMg, -, hq'⟩ := hstepNM k ih
              rw [hNs]
              exact hgoodscale _ hMg (fun _ j => c j / q k j) (fun _ j => div_pos (hc j) (hq' j)) i j
          have hsupp : ∀ k i j, (0 ≤ N k i j ∧ (0 < N k i j ↔ 0 < A i j)) ∧
              (0 ≤ M k i j ∧ (0 < M k i j ↔ 0 < A i j)) ∧ 0 < p k i ∧ 0 < q k j := by
            intro k i j
            obtain ⟨h1, h2, h3⟩ := hstepNM k (hNgood k)
            exact ⟨hNgood k i j, h1 i j, h2 i, h3 j⟩
          have hNnn : ∀ k i j, 0 ≤ N k i j := fun k i j => (hsupp k i j).1.1
          have hMnn : ∀ k i j, 0 ≤ M k i j := fun k i j => (hsupp k i j).2.1.1
          have hppos : ∀ k i, 0 < p k i := fun k i => by
            obtain ⟨j, -⟩ := hrow i; exact (hsupp k i j).2.2.1
          have hqpos : ∀ k j, 0 < q k j := fun k j => by
            obtain ⟨i, -⟩ := hcol j; exact (hsupp k i j).2.2.2
          have hNz : ∀ k i j, A i j = 0 → N k i j = 0 := fun k i j h0 =>
            le_antisymm (not_lt.1 (fun h => by have := ((hsupp k i j).1.2.1 h); linarith)) (hNnn k i j)
          have hMz : ∀ k i j, A i j = 0 → M k i j = 0 := fun k i j h0 =>
            le_antisymm (not_lt.1 (fun h => by have := ((hsupp k i j).2.1.2.1 h); linarith)) (hMnn k i j)
          have hMp : ∀ k i j, 0 < A i j → 0 < M k i j := fun k i j h => (hsupp k i j).2.1.2.2 h
          have hNp : ∀ k i j, 0 < A i j → 0 < N k i j := fun k i j h => (hsupp k i j).1.2.2 h
          -- marginals
          have hNcol : ∀ k j, ∑ i, N k i j = c j := by
            intro k j
            cases k with
            | zero =>
              simp only [hN0, ← Finset.sum_mul, ← Finset.mul_sum]
              have : 0 < ∑ i', A i' j := by
                obtain ⟨i, hi⟩ := hcol j
                exact lt_of_lt_of_le hi (Finset.single_le_sum (fun i' _ => hA i' j) (Finset.mem_univ i))
              field_simp
            | succ k =>
              simp only [hNs, ← Finset.mul_sum, ← hq]
              field_simp [(hqpos k j).ne']
          have hMrow : ∀ k i, ∑ j, M k i j = r i := by
            intro k i
            simp only [hM, ← Finset.mul_sum, ← hp]
            field_simp [(hppos k i).ne']
          have hpsum : ∀ k, ∑ i, p k i = C := by
            intro k; simp only [hp]
            calc ∑ i, ∑ j, N k i j = ∑ j, ∑ i, N k i j := Finset.sum_comm
              _ = C := by rw [hC]; exact Finset.sum_congr rfl (fun j _ => hNcol k j)
          have hMsum : ∀ k, ∑ i, ∑ j, M k i j = R := by
            intro k; rw [hR]; exact Finset.sum_congr rfl (fun i _ => hMrow k i)

          -- limits
          have hNlim : ∀ i j, Tendsto (fun k => N k i j) atTop (𝓝 (Nstar i j)) := by
            intro i j
            exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hN i) j
          have hNsnn : ∀ i j, 0 ≤ Nstar i j := fun i j =>
            ge_of_tendsto' (hNlim i j) (fun k => hNnn k i j)
          have hNsz : ∀ i j, A i j = 0 → Nstar i j = 0 := by
            intro i j h0
            have : Tendsto (fun k => N k i j) atTop (𝓝 0) := by
              simp only [hNz _ i j h0]; exact tendsto_const_nhds
            exact tendsto_nhds_unique (hNlim i j) this
          have hNscol : ∀ j, ∑ i, Nstar i j = c j := by
            intro j
            have h1 : Tendsto (fun k => ∑ i, N k i j) atTop (𝓝 (∑ i, Nstar i j)) :=
              tendsto_finsetSum _ (fun i _ => hNlim i j)
            simp only [hNcol] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          have hplim : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (ps i)) := by
            intro i
            simp only [hp, hps]
            exact tendsto_finsetSum _ (fun j _ => hNlim i j)
          have hpssum : ∑ i, ps i = C := by
            have h1 : Tendsto (fun k => ∑ i, p k i) atTop (𝓝 (∑ i, ps i)) :=
              tendsto_finsetSum _ (fun i _ => hplim i)
            simp only [hpsum] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ j, δ ≤ c j := by
            rcases isEmpty_or_nonempty κ with hκ | hκ
            · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
            · obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
              exact ⟨c j0, hc j0, fun j => hj0 j (Finset.mem_univ j)⟩
          have hRpos : ∀ i : ι, 0 < R := fun i =>
            lt_of_lt_of_le (hr i) (Finset.single_le_sum (fun i' _ => (hr i').le) (Finset.mem_univ i))
          have hqle : ∀ k j, q k j ≤ R := by
            intro k j
            rw [hq, ← hMsum k]
            apply Finset.sum_le_sum
            intro i _
            exact Finset.single_le_sum (fun j' _ => hMnn k i j') (Finset.mem_univ j)
          have hplow : ∀ k i, δ / R * r i ≤ p (k+1) i := by
            intro k i
            rw [hp, ← hMrow k i, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j _
            rw [hNs]
            apply mul_le_mul_of_nonneg_right _ (hMnn k i j)
            exact div_le_div₀ (hc j).le (hδc j) (hqpos k j) (hqle k j)
          have hpspos : ∀ i, 0 < ps i := by
            intro i
            have h1 : δ / R * r i ≤ ps i := by
              apply ge_of_tendsto (hplim i)
              rw [Filter.eventually_atTop]
              exact ⟨1, fun k hk => by obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hplow k' i⟩
            have : 0 < δ / R * r i := mul_pos (div_pos hδ (hRpos i)) (hr i)
            linarith
          have hMlim : ∀ i j, Tendsto (fun k => M k i j) atTop (𝓝 (r i / ps i * Nstar i j)) := by
            intro i j
            simp only [hM]
            exact (tendsto_const_nhds.div (hplim i) (hpspos i).ne').mul (hNlim i j)
          have hApos : ∀ i j, A i j ≠ 0 → 0 < A i j := fun i j h => lt_of_le_of_ne (hA i j) (Ne.symm h)
          obtain ⟨L, hL⟩ : ∃ L : ℕ → Matrix ι κ ℝ → ℝ, ∀ k X, L k X = ∑ i, ∑ j, X i j * Real.log (M k i j) :=
            ⟨fun k X => ∑ i, ∑ j, X i j * Real.log (M k i j), fun _ _ => rfl⟩
          have hstep : ∀ X : Matrix ι κ ℝ, (∀ i j, A i j = 0 → X i j = 0) → ∀ k,
              L (k+1) X - L k X = ∑ i, (∑ j, X i j) * Real.log (r i / p (k+1) i)
                + ∑ j, (∑ i, X i j) * Real.log (c j / q k j) := by
            intro X hX k
            have ht : ∀ i j, X i j * Real.log (M (k+1) i j) - X i j * Real.log (M k i j)
                = X i j * Real.log (r i / p (k+1) i) + X i j * Real.log (c j / q k j) := by
              intro i j
              by_cases h0 : A i j = 0
              · simp [hX i j h0]
              have hpos := hApos i j h0
              rw [hM (k+1), hNs]
              have h1 : r i / p (k+1) i ≠ 0 := (div_pos (hr i) (hppos _ i)).ne'
              have h2 : c j / q k j ≠ 0 := (div_pos (hc j) (hqpos k j)).ne'
              have h3 : M k i j ≠ 0 := (hMp k i j hpos).ne'
              rw [Real.log_mul h1 (mul_ne_zero h2 h3), Real.log_mul h2 h3]
              ring
            rw [hL, hL, ← Finset.sum_sub_distrib]
            simp_rw [← Finset.sum_sub_distrib, ht, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            exact Finset.sum_comm
          have hdsum : ∀ (F G : ι → κ → ℝ), (∀ i j, F i j ≤ G i j) → ∑ i, ∑ j, F i j = 0 →
              0 ≤ ∑ i, ∑ j, G i j := by
            intro F G h h0
            rw [← h0]; exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
          have hI1 : ∀ k, ∑ i, p (k+1) i * Real.log (p (k+1) i / r i) ≤ ∑ j, c j * Real.log (c j / q k j) := by
            intro k
            have e1 : ∑ j, c j * Real.log (c j / q k j)
                = ∑ i, ∑ j, N (k+1) i j * Real.log (c j / q k j) := by
              rw [Finset.sum_comm]; congr 1; ext j; rw [← Finset.sum_mul, hNcol]
            have e2 : ∑ i, p (k+1) i * Real.log (p (k+1) i / r i)
                = ∑ i, ∑ j, N (k+1) i j * Real.log (p (k+1) i / r i) := by
              congr 1; ext i; rw [hp, Finset.sum_mul]
            have e3 : ∑ i, ∑ j, (N (k+1) i j - M k i j * (p (k+1) i / r i)) = 0 := by
              simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hMrow, ← hp]
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_eq_zero; intro i _
              field_simp [(hr i).ne']; ring
            have := hdsum _ (fun i j => N (k+1) i j * Real.log (c j / q k j) - N (k+1) i j * Real.log (p (k+1) i / r i)) ?_ e3
            · simp only [Finset.sum_sub_distrib] at this; rw [e1, e2]; linarith
            intro i j
            by_cases h0 : A i j = 0
            · simp [hNz _ i j h0, hMz k i j h0]
            have hpos := hApos i j h0
            have h1 : 0 < p (k+1) i / r i := div_pos (hppos _ i) (hr i)
            have h2 : 0 < c j / q k j := div_pos (hc j) (hqpos k j)
            rw [← mul_sub, ← Real.log_div h2.ne' h1.ne']
            have := hwlog (N (k+1) i j) ((c j / q k j) / (p (k+1) i / r i)) (hNnn _ i j) (div_pos h2 h1)
            have e : N (k+1) i j * ((c j / q k j) / (p (k+1) i / r i))⁻¹ = M k i j * (p (k+1) i / r i) := by
              rw [hNs]; field_simp [(hqpos k j).ne', (hc j).ne', (hr i).ne', (hppos (k+1) i).ne']
            linarith
          have hI2 : ∀ k, ∑ j, c j * Real.log (c j / q k j) ≤ ∑ i, p k i * Real.log (p k i / r i) := by
            intro k
            have e1 : ∑ j, c j * Real.log (c j / q k j)
                = ∑ i, ∑ j, N k i j * Real.log (c j / q k j) := by
              rw [Finset.sum_comm]; congr 1; ext j; rw [← Finset.sum_mul, hNcol]
            have e2 : ∑ i, p k i * Real.log (p k i / r i)
                = ∑ i, ∑ j, N k i j * Real.log (p k i / r i) := by
              congr 1; ext i; rw [hp, Finset.sum_mul]
            have e3 : ∑ i, ∑ j, (N k i j - N (k+1) i j) = 0 := by
              simp only [Finset.sum_sub_distrib, ← hp, hpsum]; ring
            have := hdsum _ (fun i j => N k i j * Real.log (p k i / r i) - N k i j * Real.log (c j / q k j)) ?_ e3
            · simp only [Finset.sum_sub_distrib] at this; rw [e1, e2]; linarith
            intro i j
            by_cases h0 : A i j = 0
            · simp [hNz _ i j h0]
            have hpos := hApos i j h0
            have h1 : 0 < p k i / r i := div_pos (hppos _ i) (hr i)
            have h2 : 0 < c j / q k j := div_pos (hc j) (hqpos k j)
            rw [← mul_sub, ← Real.log_div h1.ne' h2.ne']
            have := hwlog (N k i j) ((p k i / r i) / (c j / q k j)) (hNnn _ i j) (div_pos h1 h2)
            have e : N k i j * ((p k i / r i) / (c j / q k j))⁻¹ = N (k+1) i j := by
              rw [hNs, hM]; field_simp [(hqpos k j).ne', (hc j).ne', (hr i).ne', (hppos k i).ne']
            linarith
          have hDr : ∀ k m, k ≤ m → ∑ i, p m i * Real.log (p m i / r i) ≤ ∑ i, p k i * Real.log (p k i / r i) := by
            have : Antitone (fun k => ∑ i, p k i * Real.log (p k i / r i)) :=
              antitone_nat_of_succ_le (fun k => (hI1 k).trans (hI2 k))
            intro k m hkm; exact this hkm
          have hgps : ∀ k, 0 ≤ ∑ i, ps i * Real.log (ps i / p k i) := by
            intro k
            have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
              hxlog (ps i) (p k i) (hpspos i).le (hppos k i).le (fun h => absurd h (hppos k i).ne'))
            rw [Finset.sum_sub_distrib, hpssum, hpsum] at h
            linarith
          have hPy : ∑ i, (p ℓ i - ps i) * Real.log (r i / ps i) ≤ 0 := by
            by_contra hcon
            push_neg at hcon
            set ε := ∑ i, (p ℓ i - ps i) * Real.log (r i / ps i) with hε
            have hel : Tendsto (fun k => ∑ i, (p ℓ i - ps i) * Real.log (r i / p k i)) atTop (𝓝 ε) := by
              apply tendsto_finsetSum
              intro i _
              apply Tendsto.const_mul
              apply Tendsto.log _ (div_pos (hr i) (hpspos i)).ne'
              exact tendsto_const_nhds.div (hplim i) (hpspos i).ne'
            obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1
              (hel.eventually (Ioi_mem_nhds (show ε / 2 < ε by linarith)))
            have hT : ∀ K, (L (K+1) (N ℓ) - L (K+1) Nstar) - (L K (N ℓ) - L K Nstar)
                = ∑ i, (p ℓ i - ps i) * Real.log (r i / p (K+1) i) := by
              intro K
              have h1 := hstep (N ℓ) (hNz ℓ) K
              have h2 := hstep Nstar hNsz K
              simp only [hNcol, hNscol, ← hp] at h1 h2
              have h3 : (fun i => ∑ j, Nstar i j) = ps := hps.symm
              simp only [show ∀ i, ∑ j, Nstar i j = ps i from fun i => congrFun h3 i] at h2
              simp only [sub_mul, Finset.sum_sub_distrib]
              linarith
            have hgrow : ∀ n : ℕ, (L K0 (N ℓ) - L K0 Nstar) + n * (ε / 2) ≤ L (K0 + n) (N ℓ) - L (K0 + n) Nstar := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                have h1 := hT (K0 + n)
                have h2 : ε / 2 < ∑ i, (p ℓ i - ps i) * Real.log (r i / p (K0 + n + 1) i) :=
                  hK0 (K0 + n + 1) (by omega)
                rw [show K0 + (n+1) = K0 + n + 1 by ring]
                push_cast
                linarith
            have hU : ∀ K, L K (N ℓ) ≤ ∑ i, ∑ j, N ℓ i j * r i := by
              intro K
              rw [hL]
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (hNnn ℓ i j)
              rcases (hMnn K i j).eq_or_lt with h0 | h0
              · rw [← h0, Real.log_zero]; exact (hr i).le
              · have := Real.log_le_sub_one_of_pos h0
                have : M K i j ≤ r i := by
                  rw [← hMrow K i]
                  exact Finset.single_le_sum (fun j' _ => hMnn K i j') (Finset.mem_univ j)
                linarith
            have hLlim : Tendsto (fun K => L K Nstar) atTop
                (𝓝 (∑ i, ∑ j, Nstar i j * Real.log (r i / ps i * Nstar i j))) := by
              simp only [hL]
              apply tendsto_finsetSum; intro i _
              apply tendsto_finsetSum; intro j _
              by_cases h0 : Nstar i j = 0
              · simp only [h0, zero_mul]; exact tendsto_const_nhds
              apply Tendsto.const_mul
              apply (hMlim i j).log
              exact mul_ne_zero (div_pos (hr i) (hpspos i)).ne' h0
            obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hLlim.eventually (Ioi_mem_nhds
              (show (∑ i, ∑ j, Nstar i j * Real.log (r i / ps i * Nstar i j)) - 1 <
                ∑ i, ∑ j, Nstar i j * Real.log (r i / ps i * Nstar i j) by linarith)))
            obtain ⟨n, hn⟩ := exists_nat_gt (((∑ i, ∑ j, N ℓ i j * r i) -
              ((∑ i, ∑ j, Nstar i j * Real.log (r i / ps i * Nstar i j)) - 1)
              - (L K0 (N ℓ) - L K0 Nstar)) / (ε / 2))
            have hε2 : 0 < ε / 2 := by linarith
            rw [div_lt_iff₀ hε2] at hn
            have hg := hgrow (n + N1)
            have hu := hU (K0 + (n + N1))
            have hl := hN1 (K0 + (n + N1)) (by omega)
            have : (n : ℝ) * (ε / 2) ≤ ((n + N1 : ℕ) : ℝ) * (ε / 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n N1) hε2.le
            linarith
          -- the key per-step lower bound
          have hkey : ∀ k, k + 1 ≤ ℓ → ∑ i, p ℓ i * Real.log (p ℓ i / ps i) ≤
              ∑ i, ps i * Real.log (r i / p (k+1) i) + ∑ j, c j * Real.log (c j / q k j) := by
            intro k hk
            have hd1 := hDr (k+1) ℓ hk
            have hd2 := hI1 k
            have hg := hgps (k+1)
            have e1 : ∑ i, p ℓ i * Real.log (p ℓ i / ps i) = ∑ i, p ℓ i * Real.log (p ℓ i / r i)
                + ∑ i, p ℓ i * Real.log (r i / ps i) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
              rw [← mul_add, ← Real.log_mul (div_pos (hppos ℓ i) (hr i)).ne' (div_pos (hr i) (hpspos i)).ne']
              congr 2; field_simp [(hr i).ne']
            have e2 : ∑ i, ps i * Real.log (r i / p (k+1) i) = ∑ i, ps i * Real.log (r i / ps i)
                + ∑ i, ps i * Real.log (ps i / p (k+1) i) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
              rw [← mul_add, ← Real.log_mul (div_pos (hr i) (hpspos i)).ne' (div_pos (hpspos i) (hppos _ i)).ne']
              congr 2; field_simp [(hpspos i).ne']
            have e3 : ∑ i, (p ℓ i - ps i) * Real.log (r i / ps i) = ∑ i, p ℓ i * Real.log (r i / ps i)
                - ∑ i, ps i * Real.log (r i / ps i) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
            linarith
          -- telescoping with b'
          obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ k, b k = ∑ i, ∑ j, Nstar i j * Real.log (Nstar i j / (C / R * M k i j)) :=
            ⟨_, fun _ => rfl⟩
          have hbeq : ∀ k, b k = (∑ i, ∑ j, Nstar i j * Real.log (Nstar i j)) - Real.log (C / R) * C - L k Nstar := by
            intro k
            have hNsum : ∑ i, ∑ j, Nstar i j = C := by
              calc ∑ i, ∑ j, Nstar i j = ∑ j, ∑ i, Nstar i j := Finset.sum_comm
                _ = C := by rw [hC]; exact Finset.sum_congr rfl (fun j _ => hNscol j)
            have : ∀ i j, Nstar i j * Real.log (Nstar i j / (C / R * M k i j)) =
                Nstar i j * Real.log (Nstar i j) - Real.log (C / R) * Nstar i j - Nstar i j * Real.log (M k i j) := by
              intro i j
              by_cases h0 : Nstar i j = 0
              · simp [h0]
              have hpos : 0 < A i j := hApos i j (fun h => h0 (hNsz i j h))
              have hCpos : 0 < C := lt_of_lt_of_le (hc j) (Finset.single_le_sum (fun j' _ => (hc j').le) (Finset.mem_univ j))
              have ha : C / R ≠ 0 := (div_pos hCpos (hRpos i)).ne'
              rw [Real.log_div h0 (mul_ne_zero ha (hMp k i j hpos).ne'), Real.log_mul ha (hMp k i j hpos).ne']
              ring
            rw [hb, hL]
            simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hNsum]
          have hbnn : ∀ k, 0 ≤ b k := by
            intro k
            rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
            · rw [hb]; simp
            have hR0 := hRpos i0
            have hCR : 0 ≤ C / R := div_nonneg (Finset.sum_nonneg (fun j _ => (hc j).le)) hR0.le
            have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
              hxlog (Nstar i j) (C / R * M k i j) (hNsnn i j) (mul_nonneg hCR (hMnn k i j)) (by
                intro h0
                rcases mul_eq_zero.1 h0 with h1 | h1
                · rcases (div_eq_zero_iff.1 h1) with h2 | h2
                  · exact absurd h2 (lt_of_lt_of_le (hc j) (Finset.single_le_sum (fun j' _ => (hc j').le) (Finset.mem_univ j))).ne'
                  · exact absurd h2 hR0.ne'
                · apply hNsz
                  by_contra hne
                  exact (hMp k i j (hApos i j hne)).ne' h1)))
            rw [← hb] at h
            have hNsum : ∑ i, ∑ j, Nstar i j = C := by
              calc ∑ i, ∑ j, Nstar i j = ∑ j, ∑ i, Nstar i j := Finset.sum_comm
                _ = C := by rw [hC]; exact Finset.sum_congr rfl (fun j _ => hNscol j)
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hMsum, hNsum] at h
            have : C / R * R = C := by field_simp
            linarith
          have hmain : (ℓ : ℝ) * ∑ i, p ℓ i * Real.log (p ℓ i / ps i) ≤ b 0 := by
            have htel : b 0 - b ℓ = ∑ k ∈ Finset.range ℓ, (L (k+1) Nstar - L k Nstar) := by
              rw [Finset.sum_range_sub (fun k => L k Nstar), hbeq, hbeq]; ring
            have hsum : ∑ k ∈ Finset.range ℓ, ∑ i, p ℓ i * Real.log (p ℓ i / ps i) ≤
                ∑ k ∈ Finset.range ℓ, (L (k+1) Nstar - L k Nstar) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [hstep Nstar hNsz k]
              simp only [hNscol, show ∀ i, ∑ j, Nstar i j = ps i from fun i => by rw [hps]]
              exact hkey k (Finset.mem_range.1 hk)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
            linarith [hbnn ℓ]
          have hlogb : ∀ x : ℝ, 0 < x → (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) ≤ Real.log x := by
            intro x hx
            set h : ℝ → ℝ := fun x => Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) with hh
            have hd : ∀ y : ℝ, 0 < y → HasDerivAt h ((y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) y := by
              intro y hy
              have h1 : HasDerivAt (fun x : ℝ => (x - 1) * (5 * x + 1)) (1 * (5 * y + 1) + (y - 1) * 5) y := by
                exact ((hasDerivAt_id y).sub_const 1).mul (((hasDerivAt_id y).const_mul 5).add_const 1) |>.congr_deriv (by simp)
              have h2 : HasDerivAt (fun x : ℝ => 2 * x * (x + 2)) (2 * (y + 2) + 2 * y * 1) y := by
                exact (((hasDerivAt_id y).const_mul 2).mul ((hasDerivAt_id y).add_const 2)).congr_deriv (by simp)
              have hne : 2 * y * (y + 2) ≠ 0 := by positivity
              have := (Real.hasDerivAt_log hy.ne').sub (h1.div h2 hne)
              have hy2 : y + 2 ≠ 0 := by positivity
              have hy0 : y ≠ 0 := hy.ne'
              refine this.congr_deriv ?_
              field_simp
              ring
            have hcont : ContinuousOn h (Set.Ioi 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
            have h1 : h 1 = 0 := by simp [hh]
            rcases le_total 1 x with h1x | hx1
            · have hm : MonotoneOn h (Set.Ici 1) := by
                apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (hcont.mono (fun y hy => show (0:ℝ) < y from lt_of_lt_of_le one_pos hy))
                · intro y hy; rw [interior_Ici] at hy; exact (hd y (lt_trans one_pos hy)).hasDerivWithinAt
                · intro y hy; rw [interior_Ici] at hy
                  have : (0:ℝ) < y := lt_trans one_pos hy
                  have : (0:ℝ) ≤ (y - 1) ^ 3 := pow_nonneg (by linarith [Set.mem_Ioi.mp hy]) 3
                  positivity
              have := hm (Set.self_mem_Ici) h1x h1x
              simp only [hh] at this ⊢
              have h10 : Real.log 1 - (1 - 1) * (5 * 1 + 1) / (2 * 1 * (1 + 2)) = (0:ℝ) := by simp
              linarith
            · have hm : AntitoneOn h (Set.Ioc 0 1) := by
                apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) (hcont.mono (fun y hy => hy.1))
                · intro y hy; rw [interior_Ioc] at hy; exact (hd y hy.1).hasDerivWithinAt
                · intro y hy; rw [interior_Ioc] at hy
                  have : (y - 1) ^ 3 ≤ 0 := by
                    have : y - 1 ≤ 0 := by linarith [hy.2]
                    nlinarith [sq_nonneg (y-1)]
                  apply div_nonpos_of_nonpos_of_nonneg this; positivity
              have := hm ⟨hx, hx1⟩ ⟨one_pos, le_refl 1⟩ hx1
              simp only [hh] at this ⊢
              have h10 : Real.log 1 - (1 - 1) * (5 * 1 + 1) / (2 * 1 * (1 + 2)) = (0:ℝ) := by simp
              linarith
          have hpin : ∀ (u v : ι → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) → ∑ i, u i = ∑ i, v i →
              (∑ i, |u i - v i|) ^ 2 / (2 * ∑ i, v i) ≤ ∑ i, u i * Real.log (u i / v i) := by
            intro u v hu hv huv
            have hpt : ∀ i, 3 / 2 * ((u i - v i) ^ 2 / (u i + 2 * v i)) ≤ u i * Real.log (u i / v i) - u i + v i := by
              intro i
              have hx := hlogb (u i / v i) (div_pos (hu i) (hv i))
              have hm := mul_le_mul_of_nonneg_left hx (hu i).le
              have key : u i * ((u i / v i - 1) * (5 * (u i / v i) + 1) / (2 * (u i / v i) * (u i / v i + 2)))
                  = 3 / 2 * ((u i - v i) ^ 2 / (u i + 2 * v i)) + u i - v i := by
                have h1 := (hu i).ne'
                have h2 := (hv i).ne'
                have h3 : u i + 2 * v i ≠ 0 := by linarith [hu i, hv i]
                have h4 : u i + v i * 2 ≠ 0 := by linarith [hu i, hv i]
                field_simp
                ring
              linarith
            have hs1 : ∑ i, 3 / 2 * ((u i - v i) ^ 2 / (u i + 2 * v i)) ≤ ∑ i, u i * Real.log (u i / v i) := by
              have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, huv] at this
              linarith
            have ht := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |u i - v i|)
              (g := fun i => u i + 2 * v i) (fun i _ => by linarith [hu i, hv i])
            simp only [sq_abs] at ht
            have hg : ∑ i, (u i + 2 * v i) = 3 * ∑ i, v i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, huv]; ring
            rw [hg] at ht
            rw [← Finset.mul_sum] at hs1
            have : (∑ i, |u i - v i|) ^ 2 / (2 * ∑ i, v i) = 3 / 2 * ((∑ i, |u i - v i|) ^ 2 / (3 * ∑ i, v i)) := by
              ring
            rw [this]
            linarith
          have hkl : SinkhornHall.klDiv (p ℓ) ps = ((∑ i, p ℓ i * Real.log (p ℓ i / ps i) : ℝ) : EReal) := by
            unfold SinkhornHall.klDiv
            rw [if_neg]
            rintro ⟨i, hi, -⟩
            exact (hpspos i).ne' hi
          have hmat : matKL Nstar ((C / R) • M 0) = ((b 0 : ℝ) : EReal) := by
            unfold matKL SinkhornHall.klDiv
            rw [if_neg]
            · rw [hb, Fintype.sum_prod_type]
              simp only [Matrix.smul_apply, smul_eq_mul]
            · rintro ⟨⟨i, j⟩, h1, h2⟩
              simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
              have hpos : 0 < A i j := hApos i j (fun h => h2.ne' (hNsz i j h))
              have hCpos : 0 < C := lt_of_lt_of_le (hc j) (Finset.single_le_sum (fun j' _ => (hc j').le) (Finset.mem_univ j))
              exact (mul_pos (div_pos hCpos (hRpos i)) (hMp 0 i j hpos)).ne' h1
          have hpin' := hpin (p ℓ) ps (hppos ℓ) hpspos (by rw [hpsum, hpssum])
          rw [hpssum] at hpin'
          rw [hkl, hmat]
          have e : ∀ i, |∑ j, N ℓ i j - ∑ j, Nstar i j| = |p ℓ i - ps i| := fun i => by rw [hp, hps]
          simp only [e]
          refine ⟨EReal.coe_le_coe_iff.2 hpin', ?_⟩
          rw [← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff]
          have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
          rw [le_div_iff₀ hl]
          linarith
