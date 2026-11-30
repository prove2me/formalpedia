-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:08:01.805843+00:00
-- url     : https://prove2.me/submissions/b2fc6bd1-7d84-4587-9e72-ad3b60507e6a

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement
set_option maxHeartbeats 0

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X) (hA3 : VariationallyCoherent F μ X)
    (hA4 : Assumption4 X (solutionSet F μ X))
    (α : ℕ → ℝ) (s : ℕ → ℕ) (hA2 : Assumption2 α s)
    (y₀ : EuclideanSpace ℝ (Fin d)) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (hy : IsDAGD F μ X α s y₀ y) :
    Tendsto (fun n => Metric.infDist (proj X (y n)) (solutionSet F μ X)) atTop (𝓝 0) := by
      focus
        have hsum : Summable (fun n => α (n+1)^2) ∧ ¬ Summable (fun n => α (n+1)) ∧
            Summable (delaySum α s) := by
          obtain ⟨hαpos, hsle, hreg⟩ := hA2
          rcases hreg with hreg | hreg | hreg | hreg
          · obtain ⟨⟨D, hD⟩, hsq0, hdiv0⟩ := hreg
            have hsq1 : Summable (fun n => α (n+1)^2) := (summable_nat_add_iff (f := fun n => α n ^ 2) 1).mpr hsq0
            refine ⟨hsq1, fun h => hdiv0 ((summable_nat_add_iff (f := α) 1).mp h), ?_⟩
            have hdelnn : ∀ n, 0 ≤ delaySum α s n := fun n =>
              mul_nonneg (hαpos _).le (Finset.sum_nonneg fun r _ => (hαpos _).le)
            have hb1 : ∀ n, delaySum α s n ≤ (D : ℝ) * α (n+1)^2 +
                ∑ k ∈ Finset.range D, α (n - D + k + 1)^2 := by
              intro n
              have e1 : delaySum α s n = ∑ r ∈ Finset.Ico (s n) n, α (n+1) * α (r+1) := by
                unfold delaySum; rw [Finset.mul_sum]
              have h1 : ∑ r ∈ Finset.Ico (s n) n, α (n+1) * α (r+1)
                  ≤ ∑ r ∈ Finset.Ico (s n) n, (α (n+1)^2 + α (r+1)^2) :=
                Finset.sum_le_sum fun r _ => by
                  have := two_mul_le_add_sq (α (n+1)) (α (r+1))
                  have := mul_pos (hαpos (n+1)) (hαpos (r+1))
                  linarith
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
              have h2 : ((n - s n : ℕ) : ℝ) ≤ D := by
                have := hD n; exact_mod_cast (by omega : n - s n ≤ D)
              have h3 : ∑ r ∈ Finset.Ico (s n) n, α (r+1)^2 ≤ ∑ r ∈ Finset.Ico (n - D) n, α (r+1)^2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by have := hD n; omega) le_rfl)
                  (fun r _ _ => sq_nonneg _)
              have h4 : ∑ r ∈ Finset.Ico (n - D) n, α (r+1)^2 ≤ ∑ k ∈ Finset.range D, α (n - D + k + 1)^2 := by
                rw [Finset.sum_Ico_eq_sum_range]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
                  (fun r _ _ => sq_nonneg _)
              have h5 : ((n - s n : ℕ) : ℝ) * α (n+1)^2 ≤ D * α (n+1)^2 :=
                mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
              rw [e1]; linarith
            have hs : Summable (fun n => ∑ k ∈ Finset.range D, α (n - D + k + 1)^2) := by
              refine summable_sum fun k _ => ?_
              refine (summable_nat_add_iff D).mp ?_
              refine ((summable_nat_add_iff (f := fun n => α n ^ 2) (k+1)).mpr hsq0).congr fun n => ?_
              show α (n + (k+1)) ^ 2 = α (n + D - D + k + 1) ^ 2
              congr 2; omega
            exact Summable.of_nonneg_of_le hdelnn hb1 ((hsq1.mul_left (D:ℝ)).add hs)
          · have hdelnn : ∀ n, 0 ≤ delaySum α s n := fun n =>
              mul_nonneg (hαpos _).le (Finset.sum_nonneg fun r _ => (hαpos _).le)
            obtain ⟨p, hp0, hp1, ⟨K, hK⟩, c, hc, N, hN⟩ := hreg
            have hαN : ∀ n, N ≤ n + 1 → α (n+1) = c / ((n:ℝ) + 1) := by
              intro n hn; rw [hN (n+1) hn]; push_cast; ring
            refine ⟨?_, ?_, ?_⟩
            · refine (summable_nat_add_iff N).mp ?_
              have h1 : Summable (fun n : ℕ => c^2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
                ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ) ^ 2) 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
              refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h1
              show α (n + N + 1) ^ 2 ≤ _
              rw [hαN (n+N) (by omega)]
              push_cast
              rw [div_pow, mul_one_div]
              gcongr
              linarith
            · intro h
              have h1 := (summable_nat_add_iff (f := fun n => α (n+1)) N).mpr h
              have h2 : Summable (fun n : ℕ => 1 / ((n + (N+1) : ℕ) : ℝ)) := by
                refine (h1.div_const c).congr fun n => ?_
                show α (n + N + 1) / c = _
                rw [hαN (n+N) (by omega)]; push_cast; field_simp; ring
              exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N+1)).mp h2)
            · set K' := max K 0 with hK'
              have hK'0 : 0 ≤ K' := le_max_right _ _
              have hgap : ∀ n, ((n - s n : ℕ) : ℝ) ≤ K' * ((s n : ℝ) + 1) ^ p := by
                intro n
                rw [Nat.cast_sub (hsle n)]
                have := hK n
                have : K * ((s n : ℝ) + 1) ^ p ≤ K' * ((s n : ℝ) + 1) ^ p :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
                linarith
              have hsplus : ∀ n : ℕ, (n:ℝ) + 1 ≤ (K' + 1) * ((s n : ℝ) + 1) := by
                intro n
                have h1 := hgap n
                rw [Nat.cast_sub (hsle n)] at h1
                have h2 : ((s n : ℝ) + 1) ^ p ≤ (s n : ℝ) + 1 := by
                  have := Real.rpow_le_rpow_of_exponent_le (x := (s n : ℝ) + 1) (by linarith [(s n).cast_nonneg (α := ℝ)]) hp1.le
                  rwa [Real.rpow_one] at this
                have h3 := mul_le_mul_of_nonneg_left h2 hK'0
                linarith
              obtain ⟨M, hM⟩ := exists_nat_gt ((K' + 1) * N)
              have hsN : ∀ n, M ≤ n → N ≤ s n := by
                intro n hn
                have h1 := hsplus n
                have h2 : (M:ℝ) ≤ n := by exact_mod_cast hn
                by_contra hc'
                push_neg at hc'
                have h3 : ((s n : ℝ) + 1) ≤ N := by exact_mod_cast hc'
                have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ K' + 1)
                linarith
              set Q := c^2 * K' / (K' + 1) ^ (p - 1) with hQ
              have hbound : ∀ n, M ≤ n → delaySum α s n ≤ Q * ((n:ℝ) + 1) ^ (p - 2) := by
                clear hN hK hdelnn
                intro n hn
                set S : ℝ := (s n : ℝ) + 1 with hS
                set T : ℝ := (n : ℝ) + 1 with hT
                have hS0 : 0 < S := by positivity
                have hT0 : 0 < T := by positivity
                have hterm : ∀ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c / S := by
                  intro r hr
                  rw [Finset.mem_Ico] at hr
                  rw [hαN r (by have := hsN n hn; omega)]
                  apply div_le_div_of_nonneg_left hc.le hS0
                  rw [hS]; have : (s n : ℝ) ≤ r := by exact_mod_cast hr.1
                  linarith
                have hsum1 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ ((n - s n : ℕ) : ℝ) * (c / S) := by
                  have := Finset.sum_le_card_nsmul _ _ _ hterm
                  rw [Nat.card_Ico, nsmul_eq_mul] at this
                  exact this
                have hsum2 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c * K' * S ^ (p - 1) := by
                  refine hsum1.trans ?_
                  rw [Real.rpow_sub_one hS0.ne']
                  have := mul_le_mul_of_nonneg_right (hgap n) (div_nonneg hc.le hS0.le)
                  refine this.trans (le_of_eq ?_)
                  field_simp
                  rw [hS]
                have hS1 : S ^ (p - 1) ≤ (T / (K' + 1)) ^ (p - 1) := by
                  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
                  rw [div_le_iff₀ (by linarith)]; linarith [hsplus n]
                rw [Real.div_rpow hT0.le (by linarith)] at hS1
                have e : delaySum α s n = α (n+1) * ∑ r ∈ Finset.Ico (s n) n, α (r+1) := rfl
                rw [e, hαN n (by have := hsN n hn; have := hsle n; omega)]
                have hsum3 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c * K' * (T ^ (p - 1) / (K' + 1) ^ (p - 1)) :=
                  hsum2.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
                have := mul_le_mul_of_nonneg_left hsum3 (div_nonneg hc.le hT0.le)
                refine this.trans (le_of_eq ?_)
                rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one hT0.ne' (p - 1), hQ]
                field_simp
              refine (summable_nat_add_iff M).mp ?_
              have h1 : Summable (fun n : ℕ => Q * (((n + 1 : ℕ) : ℝ)) ^ (p - 2)) :=
                ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ) ^ (p - 2)) 1).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
              have h2 := (summable_nat_add_iff (f := fun n : ℕ => Q * (((n + 1 : ℕ) : ℝ)) ^ (p - 2)) M).mpr h1
              refine Summable.of_nonneg_of_le (fun n => hdelnn _) (fun n => ?_) h2
              show delaySum α s (n + M) ≤ Q * (((n + M + 1 : ℕ) : ℝ)) ^ (p - 2)
              have := hbound (n + M) (by omega)
              push_cast at this ⊢
              exact this
          · have hdelnn : ∀ n, 0 ≤ delaySum α s n := fun n =>
              mul_nonneg (hαpos _).le (Finset.sum_nonneg fun r _ => (hαpos _).le)
            obtain ⟨⟨K, hK⟩, c, hc, N, hN⟩ := hreg
            set N0 := max N 3 with hN0
            have hlog1 : ∀ x : ℝ, 3 ≤ x → 1 ≤ Real.log x := by
              intro x hx
              rw [Real.le_log_iff_exp_le (by linarith)]
              have := Real.exp_one_lt_d9
              linarith
            have hαL : ∀ n, N0 ≤ n + 1 → α (n+1) = c / (((n:ℝ) + 1) * Real.log ((n:ℝ) + 1)) := by
              intro n hn; rw [hN (n+1) (by omega)]; push_cast; ring
            have hn3 : ∀ n, N0 ≤ n + 1 → (3:ℝ) ≤ (n:ℝ) + 1 := by
              intro n hn; have : (3:ℕ) ≤ n + 1 := by omega
              exact_mod_cast this
            -- telescoping inequality for loglog
            have htel : ∀ x : ℝ, 3 ≤ x →
                Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤ 1 / (x * Real.log x) := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hlog1 (x+1) (by linarith)
              have h1 : Real.log (Real.log (x + 1)) - Real.log (Real.log x)
                  = Real.log (Real.log (x+1) / Real.log x) := by
                rw [Real.log_div (by linarith) (by linarith)]
              have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.log (x+1) / Real.log x by positivity)
              have h3 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
                rw [← Real.log_div (by linarith) (by linarith)]
                have := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
                have e : (x+1)/x - 1 = 1/x := by field_simp; ring
                linarith
              have e2 : Real.log (x+1) / Real.log x - 1 = (Real.log (x + 1) - Real.log x) / Real.log x := by
                field_simp
              have h4 : (Real.log (x + 1) - Real.log x) / Real.log x ≤ (1 / x) / Real.log x :=
                div_le_div_of_nonneg_right h3 (by linarith)
              have e3 : (1 / x) / Real.log x = 1 / (x * Real.log x) := by field_simp
              linarith
            -- telescoping for 1/log
            have htel2 : ∀ x : ℝ, 3 ≤ x →
                1 / ((x + 1) * Real.log (x + 1) ^ 2) ≤ 1 / Real.log x - 1 / Real.log (x + 1) := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hlog1 (x+1) (by linarith)
              have hmono : Real.log x ≤ Real.log (x+1) := Real.log_le_log (by linarith) (by linarith)
              have h3 : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
                rw [← Real.log_div (by linarith) (by linarith)]
                have := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
                rw [Real.log_div (by linarith) (by linarith)] at this
                rw [Real.log_div (by linarith) (by linarith)]
                have e : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
                linarith
              have e : 1 / Real.log x - 1 / Real.log (x + 1)
                  = (Real.log (x + 1) - Real.log x) / (Real.log x * Real.log (x+1)) := by
                field_simp
              rw [e]
              calc 1 / ((x + 1) * Real.log (x + 1) ^ 2)
                  = (1 / (x+1)) / (Real.log (x+1) * Real.log (x+1)) := by field_simp
                _ ≤ (Real.log (x + 1) - Real.log x) / (Real.log (x+1) * Real.log (x+1)) :=
                    div_le_div_of_nonneg_right h3 (by positivity)
                _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity)
                      (mul_le_mul_of_nonneg_right hmono (by linarith))
            refine ⟨?_, ?_, ?_⟩
            · refine (summable_nat_add_iff N0).mp ?_
              have h1 : Summable (fun n : ℕ => c^2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
                ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ) ^ 2) 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
              refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h1
              show α (n + N0 + 1) ^ 2 ≤ _
              have h3 := hn3 (n + N0) (by omega)
              have hl := hlog1 _ h3
              have hα := hαpos (n + N0 + 1)
              have hle : α (n + N0 + 1) ≤ c / ((n + N0 : ℕ) + 1 : ℝ) := by
                rw [hαL (n+N0) (by omega)]
                apply div_le_div_of_nonneg_left hc.le (by positivity)
                exact le_mul_of_one_le_right (by positivity) hl
              have h4 : c / ((n + N0 : ℕ) + 1 : ℝ) ≤ c / ((n + 1 : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_left hc.le (by positivity)
                push_cast; linarith [(N0 : ℕ).cast_nonneg (α := ℝ)]
              have := pow_le_pow_left₀ hα.le (hle.trans h4) 2
              refine this.trans (le_of_eq ?_)
              rw [div_pow, mul_one_div]
            · intro h
              have hs := (summable_nat_add_iff (f := fun n => α (n+1)) N0).mpr h
              set L : ℕ → ℝ := fun k => Real.log (Real.log ((k:ℝ) + N0 + 1)) with hLdef
              have hbound : ∀ k, c * (L k - L 0) ≤ ∑' n, α (n + N0 + 1) := by
                intro k
                have h1 : ∀ n, c * (L (n+1) - L n) ≤ α (n + N0 + 1) := by
                  intro n
                  have h3 := hn3 (n+N0) (by omega)
                  have ht := htel _ h3
                  rw [hαL (n+N0) (by omega)]
                  have e1 : L (n+1) = Real.log (Real.log (((n+N0 : ℕ):ℝ) + 1 + 1)) := by
                    show Real.log (Real.log (((n+1 : ℕ):ℝ) + N0 + 1)) = _
                    congr 2; push_cast; ring
                  have e0 : L n = Real.log (Real.log (((n+N0 : ℕ):ℝ) + 1)) := by
                    show Real.log (Real.log (((n : ℕ):ℝ) + N0 + 1)) = _
                    congr 2; push_cast; ring
                  rw [e1, e0]
                  have := mul_le_mul_of_nonneg_left ht hc.le
                  refine this.trans (le_of_eq ?_)
                  field_simp
                calc c * (L k - L 0) = ∑ n ∈ Finset.range k, c * (L (n+1) - L n) := by
                      rw [← Finset.mul_sum, Finset.sum_range_sub]
                  _ ≤ ∑ n ∈ Finset.range k, α (n + N0 + 1) := Finset.sum_le_sum fun n _ => h1 n
                  _ ≤ _ := hs.sum_le_tsum _ (fun i _ => (hαpos _).le)
              have hin : Tendsto (fun k : ℕ => (k:ℝ) + N0 + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
              have htend : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hin)
              obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (L 0 + (∑' n, α (n+N0+1)) / c + 1)).exists
              have h1 := hbound k
              have h2 : c * ((∑' n, α (n+N0+1)) / c + 1) < c * (L k - L 0) :=
                mul_lt_mul_of_pos_left (by linarith) hc
              have h3 : c * ((∑' n, α (n+N0+1)) / c + 1) = (∑' n, α (n+N0+1)) + c := by field_simp
              linarith
            · set K' := max K 0 with hK'
              have hK'0 : 0 ≤ K' := le_max_right _ _
              have hgap : ∀ n, ((n - s n : ℕ) : ℝ) ≤ K' * ((s n : ℝ) + 1) := by
                intro n
                rw [Nat.cast_sub (hsle n)]
                have := hK n
                have : K * ((s n : ℝ) + 1) ≤ K' * ((s n : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
                linarith
              have hsplus : ∀ n : ℕ, (n:ℝ) + 1 ≤ (K' + 1) * ((s n : ℝ) + 1) := by
                intro n
                have h1 := hgap n
                rw [Nat.cast_sub (hsle n)] at h1
                linarith
              -- summable comparison
              set w : ℕ → ℝ := fun n => 1 / (((n:ℝ) + 1) * Real.log ((n:ℝ) + 1) ^ 2) with hw
              have hwsum : Summable w := by
                refine (summable_nat_add_iff 3).mp ?_
                refine summable_of_sum_range_le (c := 1 / Real.log 3) (fun n => ?_) (fun k => ?_)
                · show 0 ≤ 1 / ((((n + 3 : ℕ) : ℝ) + 1) * Real.log (((n + 3 : ℕ) : ℝ) + 1) ^ 2)
                  positivity
                · have h1 : ∀ n, w (n + 3) ≤ 1 / Real.log ((n:ℝ) + 3) - 1 / Real.log (((n+1 : ℕ) : ℝ) + 3) := by
                    intro n
                    have := htel2 ((n:ℝ) + 3) (by linarith [(n:ℕ).cast_nonneg (α := ℝ)])
                    show 1 / ((((n + 3 : ℕ) : ℝ) + 1) * Real.log (((n + 3 : ℕ) : ℝ) + 1) ^ 2) ≤ _
                    push_cast
                    convert this using 3 <;> ring_nf
                  calc ∑ i ∈ Finset.range k, w (i + 3)
                      ≤ ∑ i ∈ Finset.range k, (1 / Real.log ((i:ℝ) + 3) - 1 / Real.log (((i+1 : ℕ) : ℝ) + 3)) :=
                        Finset.sum_le_sum fun i _ => h1 i
                    _ = 1 / Real.log ((0:ℕ) + 3) - 1 / Real.log ((k:ℕ) + 3) := by
                        rw [Finset.sum_range_sub' (fun i : ℕ => 1 / Real.log ((i:ℝ) + 3))]
                    _ ≤ 1 / Real.log 3 := by
                        have : 0 ≤ 1 / Real.log ((k:ℕ) + 3 : ℝ) := by
                          have := hlog1 ((k:ℝ) + 3) (by linarith [(k:ℕ).cast_nonneg (α := ℝ)])
                          positivity
                        simp only [Nat.cast_zero, zero_add]
                        linarith
              obtain ⟨M, hM⟩ := exists_nat_gt ((K' + 1) * N0 + (K' + 1) ^ 2)
              set Q := 2 * c ^ 2 * K' with hQ
              have hbound : ∀ n, M ≤ n → delaySum α s n ≤ Q * w n := by
                clear htel htel2 hwsum hN hK hdelnn
                intro n hn
                set S : ℝ := (s n : ℝ) + 1 with hS
                set T : ℝ := (n : ℝ) + 1 with hT
                have hMn : (M:ℝ) ≤ n := by exact_mod_cast hn
                have hTS := hsplus n
                have hSN : N0 ≤ s n + 1 := by
                  by_contra hc'
                  push_neg at hc'
                  have h3 : ((s n : ℝ) + 1) ≤ N0 := by exact_mod_cast hc'.le
                  have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ K' + 1)
                  linarith [sq_nonneg (K' + 1)]
                have hS3 : (3:ℝ) ≤ S := by
                  have : (3:ℕ) ≤ s n + 1 := le_trans (le_max_right _ _) hSN
                  rw [hS]; exact_mod_cast this
                have hST : S ≤ T := by rw [hS, hT]; have : (s n : ℝ) ≤ n := by exact_mod_cast hsle n
                                       linarith
                have hlS := hlog1 S hS3
                have hlT := hlog1 T (by linarith)
                have hS0 : 0 < S := by linarith
                have hT0 : 0 < T := by linarith
                have hterm : ∀ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c / (S * Real.log S) := by
                  intro r hr
                  rw [Finset.mem_Ico] at hr
                  rw [hαL r (by omega)]
                  have hSr : S ≤ (r:ℝ) + 1 := by
                    rw [hS]; have : (s n : ℝ) ≤ r := by exact_mod_cast hr.1
                    linarith
                  apply div_le_div_of_nonneg_left hc.le (by positivity)
                  exact mul_le_mul hSr (Real.log_le_log hS0 hSr) (by linarith) (by linarith)
                have hsum1 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c * K' / Real.log S := by
                  have := Finset.sum_le_card_nsmul _ _ _ hterm
                  rw [Nat.card_Ico, nsmul_eq_mul] at this
                  refine this.trans ?_
                  have := mul_le_mul_of_nonneg_right (hgap n) (div_nonneg hc.le (by positivity : (0:ℝ) ≤ S * Real.log S))
                  refine this.trans (le_of_eq ?_)
                  rw [← hS]; field_simp
                have hlogS : Real.log T ≤ 2 * Real.log S := by
                  have h1 : Real.log T ≤ Real.log (K' + 1) + Real.log S := by
                    rw [← Real.log_mul (by linarith) (by linarith)]
                    exact Real.log_le_log hT0 hTS
                  have h2 : 2 * Real.log (K' + 1) ≤ Real.log T := by
                    have e : (2:ℝ) * Real.log (K' + 1) = Real.log ((K' + 1) ^ 2) := by
                      rw [Real.log_pow]; norm_num
                    rw [e]
                    apply Real.log_le_log (by positivity)
                    have : 0 ≤ (K' + 1) * (N0:ℝ) := by positivity
                    rw [hT]; linarith
                  linarith
                have hsum2 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ 2 * c * K' / Real.log T := by
                  refine hsum1.trans ?_
                  rw [div_le_div_iff₀ (by linarith) (by linarith)]
                  have : 0 ≤ c * K' := by positivity
                  have := mul_le_mul_of_nonneg_left hlogS this
                  linarith
                have e : delaySum α s n = α (n+1) * ∑ r ∈ Finset.Ico (s n) n, α (r+1) := rfl
                rw [e, hαL n (by have := hsle n; omega)]
                have := mul_le_mul_of_nonneg_left hsum2 (div_nonneg hc.le (by positivity : (0:ℝ) ≤ T * Real.log T))
                refine this.trans (le_of_eq ?_)
                rw [hQ, hw]
                simp only
                rw [← hT]
                field_simp
              refine (summable_nat_add_iff M).mp ?_
              have h2 := (summable_nat_add_iff (f := fun n => Q * w n) M).mpr (hwsum.mul_left Q)
              exact Summable.of_nonneg_of_le (fun n => hdelnn _) (fun n => hbound (n + M) (by omega)) h2
          · have hdelnn : ∀ n, 0 ≤ delaySum α s n := fun n =>
              mul_nonneg (hαpos _).le (Finset.sum_nonneg fun r _ => (hαpos _).le)
            obtain ⟨q, hq1, ⟨K, hK⟩, c, hc, N, hN⟩ := hreg
            set N0 := max N 16 with hN0
            have hlo : ∀ a b : ℝ, 0 < a → 0 < b → (a - b) / a ≤ Real.log a - Real.log b := by
              intro a b ha hb
              have := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
              rw [Real.log_div hb.ne' ha.ne'] at this
              have e : b / a - 1 = -((a - b) / a) := by rw [sub_div, div_self ha.ne']; ring
              linarith
            have hhi : ∀ a b : ℝ, 0 < a → 0 < b → Real.log a - Real.log b ≤ (a - b) / b := by
              intro a b ha hb
              have := Real.log_le_sub_one_of_pos (show 0 < a / b by positivity)
              rw [Real.log_div ha.ne' hb.ne'] at this
              have e : a / b - 1 = (a - b) / b := by rw [sub_div, div_self hb.ne']
              linarith
            have hlog1 : ∀ x : ℝ, 16 ≤ x → 1 ≤ Real.log x := by
              intro x hx
              rw [Real.le_log_iff_exp_le (by linarith)]
              have := Real.exp_one_lt_d9
              linarith
            have hll1 : ∀ x : ℝ, 16 ≤ x → 1 ≤ Real.log (Real.log x) := by
              intro x hx
              have h1 := hlog1 x hx
              rw [Real.le_log_iff_exp_le (by linarith)]
              have h2 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
              have h3 : Real.log 16 = 4 * Real.log 2 := by
                rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
              have := Real.log_two_gt_d9
              have := Real.exp_one_lt_d9
              linarith
            set f : ℝ → ℝ := fun x => 1 / (x * Real.log x * Real.log (Real.log x)) with hf
            set L3 : ℝ → ℝ := fun x => Real.log (Real.log (Real.log x)) with hL3
            have hαf : ∀ n, N0 ≤ n + 1 → α (n+1) = c * f ((n:ℝ) + 1) := by
              intro n hn; rw [hN (n+1) (by omega)]; simp only [hf]; push_cast; ring
            have hn16 : ∀ n, N0 ≤ n + 1 → (16:ℝ) ≤ (n:ℝ) + 1 := by
              intro n hn; have : (16:ℕ) ≤ n + 1 := by omega
              exact_mod_cast this
            have hLLlo : ∀ x : ℝ, 16 ≤ x → 1 / ((x+1) * Real.log (x+1)) ≤
                Real.log (Real.log (x+1)) - Real.log (Real.log x) := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hlog1 (x+1) (by linarith)
              have h1 := hlo (Real.log (x+1)) (Real.log x) (by linarith) (by linarith)
              have h2 := hlo (x+1) x (by linarith) (by linarith)
              have e : (x + 1 - x) / (x+1) = 1/(x+1) := by ring
              rw [e] at h2
              have h3 : (1/(x+1)) / Real.log (x+1) ≤ (Real.log (x+1) - Real.log x) / Real.log (x+1) :=
                div_le_div_of_nonneg_right h2 (by linarith)
              have e2 : (1/(x+1)) / Real.log (x+1) = 1 / ((x+1) * Real.log (x+1)) := by rw [div_div]
              linarith
            have hLLhi : ∀ x : ℝ, 16 ≤ x → Real.log (Real.log (x+1)) - Real.log (Real.log x)
                ≤ 1 / (x * Real.log x) := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hlog1 (x+1) (by linarith)
              have h1 := hhi (Real.log (x+1)) (Real.log x) (by linarith) (by linarith)
              have h2 := hhi (x+1) x (by linarith) (by linarith)
              have e : (x + 1 - x) / x = 1/x := by ring
              rw [e] at h2
              have h3 : (Real.log (x+1) - Real.log x) / Real.log x ≤ (1/x) / Real.log x :=
                div_le_div_of_nonneg_right h2 (by linarith)
              have e2 : (1/x) / Real.log x = 1 / (x * Real.log x) := by rw [div_div]
              linarith
            have hL3lo : ∀ x : ℝ, 16 ≤ x → f (x+1) ≤ L3 (x+1) - L3 x := by
              intro x hx
              have hl := hll1 x hx
              have hl' := hll1 (x+1) (by linarith)
              have h1 := hlo (Real.log (Real.log (x+1))) (Real.log (Real.log x)) (by linarith) (by linarith)
              have h2 := hLLlo x hx
              have h3 : (1 / ((x+1) * Real.log (x+1))) / Real.log (Real.log (x+1)) ≤
                  (Real.log (Real.log (x+1)) - Real.log (Real.log x)) / Real.log (Real.log (x+1)) :=
                div_le_div_of_nonneg_right h2 (by linarith)
              have e2 : (1 / ((x+1) * Real.log (x+1))) / Real.log (Real.log (x+1)) = f (x+1) := by
                simp only [hf]; rw [div_div]
              simp only [hL3]
              linarith
            have hL3hi : ∀ x : ℝ, 16 ≤ x → L3 (x+1) - L3 x ≤ f x := by
              intro x hx
              have hl := hll1 x hx
              have hl' := hll1 (x+1) (by linarith)
              have h1 := hhi (Real.log (Real.log (x+1))) (Real.log (Real.log x)) (by linarith) (by linarith)
              have h2 := hLLhi x hx
              have h3 : (Real.log (Real.log (x+1)) - Real.log (Real.log x)) / Real.log (Real.log x) ≤
                  (1 / (x * Real.log x)) / Real.log (Real.log x) :=
                div_le_div_of_nonneg_right h2 (by linarith)
              have e2 : (1 / (x * Real.log x)) / Real.log (Real.log x) = f x := by
                simp only [hf]; rw [div_div]
              simp only [hL3]
              linarith
            have hfle : ∀ x : ℝ, 16 ≤ x → f x ≤ 1 / x := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hll1 x hx
              simp only [hf]
              apply div_le_div_of_nonneg_left zero_le_one (by linarith)
              have : 1 ≤ Real.log x * Real.log (Real.log x) := one_le_mul_of_one_le_of_one_le hl hl'
              rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) this
            have hfpos : ∀ x : ℝ, 16 ≤ x → 0 < f x := by
              intro x hx
              have hl := hlog1 x hx
              have hl' := hll1 x hx
              simp only [hf]; apply div_pos one_pos; apply mul_pos (mul_pos _ _) <;> linarith
            clear_value f L3
            refine ⟨?_, ?_, ?_⟩
            · refine (summable_nat_add_iff N0).mp ?_
              have h1 : Summable (fun n : ℕ => c^2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
                ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ) ^ 2) 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
              refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h1
              show α (n + N0 + 1) ^ 2 ≤ _
              have h3 := hn16 (n + N0) (by omega)
              have hα := hαpos (n + N0 + 1)
              have hle : α (n + N0 + 1) ≤ c / ((n + N0 : ℕ) + 1 : ℝ) := by
                rw [hαf (n+N0) (by omega), div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left (hfle _ h3) hc.le
              have h4 : c / ((n + N0 : ℕ) + 1 : ℝ) ≤ c / ((n + 1 : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_left hc.le (by positivity)
                push_cast; linarith [(N0 : ℕ).cast_nonneg (α := ℝ)]
              have := pow_le_pow_left₀ hα.le (hle.trans h4) 2
              refine this.trans (le_of_eq ?_)
              rw [div_pow, mul_one_div]
            · intro h
              have hs := (summable_nat_add_iff (f := fun n => α (n+1)) N0).mpr h
              set L : ℕ → ℝ := fun k => L3 ((k:ℝ) + N0 + 1) with hLdef
              have hbound : ∀ k, c * (L k - L 0) ≤ ∑' n, α (n + N0 + 1) := by
                intro k
                have h1 : ∀ n, c * (L (n+1) - L n) ≤ α (n + N0 + 1) := by
                  intro n
                  have h3 := hn16 (n+N0) (by omega)
                  have ht := hL3hi _ h3
                  rw [hαf (n+N0) (by omega)]
                  have e1 : L (n+1) = L3 (((n+N0 : ℕ):ℝ) + 1 + 1) := by
                    simp only [hLdef]; congr 1; push_cast; ring
                  have e0 : L n = L3 (((n+N0 : ℕ):ℝ) + 1) := by
                    simp only [hLdef]; congr 1; push_cast; ring
                  rw [e1, e0]
                  exact mul_le_mul_of_nonneg_left ht hc.le
                calc c * (L k - L 0) = ∑ n ∈ Finset.range k, c * (L (n+1) - L n) := by
                      rw [← Finset.mul_sum, Finset.sum_range_sub]
                  _ ≤ ∑ n ∈ Finset.range k, α (n + N0 + 1) := Finset.sum_le_sum fun n _ => h1 n
                  _ ≤ _ := hs.sum_le_tsum _ (fun i _ => (hαpos _).le)
              have hin : Tendsto (fun k : ℕ => (k:ℝ) + N0 + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
              have htend : Tendsto L atTop atTop := by
                rw [hLdef, hL3]
                exact Real.tendsto_log_atTop.comp
                  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hin))
              obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (L 0 + (∑' n, α (n+N0+1)) / c + 1)).exists
              have h1 := hbound k
              have h2 : c * ((∑' n, α (n+N0+1)) / c + 1) < c * (L k - L 0) :=
                mul_lt_mul_of_pos_left (by linarith) hc
              have h3 : c * ((∑' n, α (n+N0+1)) / c + 1) = (∑' n, α (n+N0+1)) + c := by rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one]
              linarith
            · set K' := max K 0 with hK'
              have hK'0 : 0 ≤ K' := le_max_right _ _
              have hgap : ∀ n, ((n - s n : ℕ) : ℝ) ≤ K' * ((s n : ℝ) + 1) ^ q := by
                intro n
                rw [Nat.cast_sub (hsle n)]
                have hk1 := hK n
                have hk2 : K * ((s n : ℝ) + 1) ^ q ≤ K' * ((s n : ℝ) + 1) ^ q :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
                linarith only [hk1, hk2]
              have hsplus : ∀ n : ℕ, (n:ℝ) + 1 ≤ (K' + 1) * ((s n : ℝ) + 1) ^ q := by
                intro n
                have h1 := hgap n
                rw [Nat.cast_sub (hsle n)] at h1
                have h2 : (s n : ℝ) + 1 ≤ ((s n : ℝ) + 1) ^ q := by
                  have := Real.rpow_le_rpow_of_exponent_le (x := (s n : ℝ) + 1) (by linarith [(s n).cast_nonneg (α := ℝ)]) hq1
                  rwa [Real.rpow_one] at this
                linarith only [h1, h2]
              set B : ℝ := max (N0 : ℝ) (max (K' + 1) (Real.exp (Real.exp (2 * q)))) with hB
              have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
              obtain ⟨M, hM⟩ := exists_nat_gt ((K' + 1) * (B + 1) ^ q)
              have hsB : ∀ n, M ≤ n → B ≤ s n := by
                intro n hn
                by_contra hc'
                push_neg at hc'
                have h1 := hsplus n
                have h2 : (M:ℝ) ≤ n := by exact_mod_cast hn
                have h3 : ((s n : ℝ) + 1) ^ q ≤ (B + 1) ^ q :=
                  Real.rpow_le_rpow (by positivity) (by linarith only [hc']) (by linarith only [hq1])
                have := mul_le_mul_of_nonneg_left h3 (by linarith only [hK'0] : (0:ℝ) ≤ K' + 1)
                linarith only [h1, h2, this, hM]
              set w : ℕ → ℝ := fun n => 1 / (((n:ℝ) + 1) * Real.log ((n:ℝ) + 1) *
                Real.log (Real.log ((n:ℝ) + 1)) ^ 2) with hw
              have htelw : ∀ x : ℝ, 16 ≤ x → 1 / ((x+1) * Real.log (x+1) * Real.log (Real.log (x+1)) ^ 2)
                  ≤ 1 / Real.log (Real.log x) - 1 / Real.log (Real.log (x+1)) := by
                intro x hx
                have hl := hll1 x hx
                have hl' := hll1 (x+1) (by linarith)
                have hlg := hlog1 (x+1) (by linarith)
                have h3 := hLLlo x hx
                have hmono : Real.log (Real.log x) ≤ Real.log (Real.log (x+1)) := by
                  have : 0 < 1 / ((x+1) * Real.log (x+1)) := by positivity
                  linarith
                have e : 1 / Real.log (Real.log x) - 1 / Real.log (Real.log (x+1))
                  = (Real.log (Real.log (x+1)) - Real.log (Real.log x)) /
                      (Real.log (Real.log x) * Real.log (Real.log (x+1))) := by
                  rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
                rw [e]
                calc 1 / ((x+1) * Real.log (x+1) * Real.log (Real.log (x+1)) ^ 2)
                    = (1 / ((x+1) * Real.log (x+1))) /
                        (Real.log (Real.log (x+1)) * Real.log (Real.log (x+1))) := by rw [div_div, sq]
                  _ ≤ (Real.log (Real.log (x+1)) - Real.log (Real.log x)) /
                        (Real.log (Real.log (x+1)) * Real.log (Real.log (x+1))) :=
                      div_le_div_of_nonneg_right h3 (by positivity)
                  _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity)
                        (mul_le_mul_of_nonneg_right hmono (by linarith))
              have hwsum : Summable w := by
                refine (summable_nat_add_iff 16).mp ?_
                refine summable_of_sum_range_le (c := 1 / Real.log (Real.log 16)) (fun n => ?_) (fun k => ?_)
                · show 0 ≤ w (n + 16)
                  have h : (16:ℝ) ≤ ((n + 16 : ℕ) : ℝ) + 1 := by
                    push_cast; linarith [(n:ℕ).cast_nonneg (α := ℝ)]
                  have := hlog1 _ h; have := hll1 _ h
                  simp only [hw]
                  apply div_nonneg zero_le_one
                  apply mul_nonneg (mul_nonneg _ _) (sq_nonneg _) <;> linarith
                · have h1 : ∀ n : ℕ, w (n + 16) ≤ 1 / Real.log (Real.log ((n:ℝ) + 16)) -
                      1 / Real.log (Real.log (((n+1 : ℕ) : ℝ) + 16)) := by
                    intro n
                    have := htelw ((n:ℝ) + 16) (by linarith [(n:ℕ).cast_nonneg (α := ℝ)])
                    have e1 : ((n + 16 : ℕ) : ℝ) + 1 = ((n:ℝ) + 16) + 1 := by push_cast; ring
                    have e2 : ((n+1:ℕ):ℝ) + 16 = ((n:ℝ)+16) + 1 := by push_cast; ring
                    simp only [hw]; rw [e1, e2]; exact this
                  calc ∑ i ∈ Finset.range k, w (i + 16)
                      ≤ ∑ i ∈ Finset.range k, (1 / Real.log (Real.log ((i:ℝ) + 16)) -
                          1 / Real.log (Real.log (((i+1 : ℕ) : ℝ) + 16))) :=
                        Finset.sum_le_sum fun i _ => h1 i
                    _ = 1 / Real.log (Real.log ((0:ℕ) + 16)) - 1 / Real.log (Real.log ((k:ℕ) + 16)) := by
                        rw [Finset.sum_range_sub' (fun i : ℕ => 1 / Real.log (Real.log ((i:ℝ) + 16)))]
                    _ ≤ 1 / Real.log (Real.log 16) := by
                        have : 0 ≤ 1 / Real.log (Real.log ((k:ℕ) + 16 : ℝ)) := by
                          have := hll1 ((k:ℝ) + 16) (by linarith [(k:ℕ).cast_nonneg (α := ℝ)])
                          positivity
                        simp only [Nat.cast_zero, zero_add]
                        linarith
              set Q := 4 * c ^ 2 * q with hQ
              have hbound : ∀ n, M ≤ n → delaySum α s n ≤ Q * w n := by
                clear hlo hLLlo hLLhi hL3hi hfle hfpos hgap htelw hwsum hK hN hdelnn
                intro n hn
                have hB' := hsB n hn
                have hSN0 : (N0:ℝ) ≤ s n := le_trans (le_max_left _ _) hB'
                have hSK : K' + 1 ≤ (s n : ℝ) :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB'
                have hSE : Real.exp (Real.exp (2 * q)) ≤ (s n : ℝ) :=
                  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB'
                have hSN0n : N0 ≤ s n := by exact_mod_cast hSN0
                have hsn := hsle n
                have hsplusn := hsplus n
                have h16N0 : (16:ℝ) ≤ (N0:ℝ) := by
                  have : ((16:ℕ):ℝ) ≤ (N0:ℝ) := by exact_mod_cast le_max_right N 16
                  simpa using this
                have hinner : ∀ m, s n ≤ m → ∑ r ∈ Finset.Ico (s n) m, α (r+1) ≤
                    c * (L3 m - L3 (s n)) := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => simp
                  | succ m hm ih =>
                    rw [Finset.sum_Ico_succ_top hm]
                    have hm16 : (16:ℝ) ≤ (m:ℝ) := by
                      have h1 : (s n : ℝ) ≤ m := by exact_mod_cast hm
                      linarith only [h1, hSN0, h16N0]
                    have h3 := mul_le_mul_of_nonneg_left (hL3lo (m:ℝ) hm16) hc.le
                    rw [hαf m (by omega)]
                    push_cast
                    linarith only [h3, ih]
                set S : ℝ := (s n : ℝ) with hS
                set T : ℝ := (n : ℝ) + 1 with hT
                have hS16 : (16:ℝ) ≤ S := le_trans h16N0 hSN0
                have hSn : S ≤ (n:ℝ) := by rw [hS]; exact_mod_cast hsn
                have hn16 : (16:ℝ) ≤ (n:ℝ) := le_trans hS16 hSn
                have hT16 : (16:ℝ) ≤ T := by rw [hT]; linarith only [hn16]
                have hlS := hlog1 S hS16
                have hllS := hll1 S hS16
                have hln := hlog1 (n:ℝ) hn16
                have hlln := hll1 (n:ℝ) hn16
                have hlT := hlog1 T hT16
                have hllT := hll1 T hT16
                have hS0 : 0 < S := by linarith only [hS16]
                have hlS0 : 0 < Real.log S := by linarith only [hlS]
                have hllS0 : 0 < Real.log (Real.log S) := by linarith only [hllS]
                have hlT0' : 0 < Real.log T := by linarith only [hlT]
                have hllT0' : 0 < Real.log (Real.log T) := by linarith only [hllT]
                have hmonoT : L3 (n:ℝ) ≤ L3 T := by
                  simp only [hL3]
                  apply Real.log_le_log (by linarith only [hlln])
                  apply Real.log_le_log (by linarith only [hln])
                  apply Real.log_le_log (by linarith only [hn16]) (by rw [hT]; linarith only)
                have hlogT : Real.log T ≤ (2 * q + 1) * Real.log S := by
                  have hSp : 0 < S + 1 := by linarith only [hS16]
                  have hK1 : 0 < K' + 1 := by linarith only [hK'0]
                  have h1 : Real.log T ≤ Real.log (K' + 1) + q * Real.log (S + 1) := by
                    rw [← Real.log_rpow hSp, ← Real.log_mul hK1.ne' (by positivity)]
                    exact Real.log_le_log (by linarith only [hT16]) hsplusn
                  have h2 : Real.log (K' + 1) ≤ Real.log S := Real.log_le_log hK1 hSK
                  have h3 : Real.log (S + 1) ≤ 2 * Real.log S := by
                    have e : (2:ℝ) * Real.log S = Real.log (S ^ 2) := by rw [Real.log_pow]; norm_num
                    rw [e]; apply Real.log_le_log hSp
                    have := mul_le_mul_of_nonneg_right hS16 hS0.le
                    rw [sq]; linarith only [this, hS16]
                  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hq1] : (0:ℝ) ≤ q)
                  linarith only [h1, h2, h4]
                have hLLd : Real.log (Real.log T) - Real.log (Real.log S) ≤ 2 * q := by
                  have h1 := hhi (Real.log T) (Real.log S) hlT0' hlS0
                  have h2 : (Real.log T - Real.log S) / Real.log S ≤ 2 * q := by
                    rw [div_le_iff₀ hlS0]; linarith only [hlogT]
                  linarith only [h1, h2]
                have hLLS : 2 * q ≤ Real.log (Real.log S) := by
                  rw [Real.le_log_iff_exp_le hlS0, Real.le_log_iff_exp_le hS0]
                  exact hSE
                have hL3d : L3 T - L3 S ≤ 2 * q / Real.log (Real.log S) := by
                  have h1 := hhi (Real.log (Real.log T)) (Real.log (Real.log S)) hllT0' hllS0
                  have h2 : (Real.log (Real.log T) - Real.log (Real.log S)) / Real.log (Real.log S)
                      ≤ 2 * q / Real.log (Real.log S) := div_le_div_of_nonneg_right hLLd hllS0.le
                  simp only [hL3]; linarith only [h1, h2]
                have hq2 : 2 * q / Real.log (Real.log S) ≤ 4 * q / Real.log (Real.log T) := by
                  rw [div_le_div_iff₀ hllS0 hllT0']
                  have hT2 : Real.log (Real.log T) ≤ 2 * Real.log (Real.log S) := by
                    linarith only [hLLd, hLLS]
                  have := mul_le_mul_of_nonneg_left hT2 (by linarith only [hq1] : (0:ℝ) ≤ 2 * q)
                  linarith only [this]
                have hin2 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) ≤ c * (4 * q / Real.log (Real.log T)) := by
                  have h1 := hinner n hsn
                  have h3 : L3 (n:ℝ) - L3 S ≤ 4 * q / Real.log (Real.log T) := by
                    linarith only [hmonoT, hL3d, hq2]
                  have h2 : c * (L3 n - L3 S) ≤ c * (4 * q / Real.log (Real.log T)) :=
                    mul_le_mul_of_nonneg_left h3 hc.le
                  exact h1.trans h2
                have e : delaySum α s n = α (n+1) * ∑ r ∈ Finset.Ico (s n) n, α (r+1) := rfl
                rw [e]
                have h1 := mul_le_mul_of_nonneg_left hin2 (hαpos (n+1)).le
                refine h1.trans (le_of_eq ?_)
                rw [hαf n (by omega)]
                have hT0 : T ≠ 0 := by linarith only [hT16]
                have hlT0 : Real.log T ≠ 0 := hlT0'.ne'
                have hllT0 : Real.log (Real.log T) ≠ 0 := hllT0'.ne'
                simp only [hf, hw, hQ]
                rw [← hT]
                field_simp
              refine (summable_nat_add_iff M).mp ?_
              have h2 := (summable_nat_add_iff (f := fun n => Q * w n) M).mpr (hwsum.mul_left Q)
              exact Summable.of_nonneg_of_le (fun n => hdelnn _) (fun n => hbound (n + M) (by omega)) h2
        obtain ⟨hsq, hdiv, hdel⟩ := hsum
        obtain ⟨hαpos, hsle, -⟩ := hA2
        rcases (solutionSet F μ X).eq_empty_or_nonempty with hE | ⟨xs, hxs⟩
        · simp only [hE, Metric.infDist_empty]; exact tendsto_const_nhds
        set Xs := solutionSet F μ X with hXsdef
        set g := meanGrad F μ with hgdef
        have hspec : ∀ y : EuclideanSpace ℝ (Fin d),
            proj X y ∈ X ∧ ∀ w ∈ X, ‖y - proj X y‖ ≤ ‖y - w‖ := by
          intro y
          have hex : ∃ p ∈ X, ∀ w ∈ X, ‖y - p‖ ≤ ‖y - w‖ := by
            obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
              (show ContinuousOn (fun w => ‖y - w‖) X by fun_prop)
            exact ⟨p, hp, fun w hw => hmin hw⟩
          have : proj X y = Classical.choose hex := by
            show SolodovSvaiterVI.Alg21.projOnto X y = _
            unfold SolodovSvaiterVI.Alg21.projOnto
            rw [dif_pos hex]
          rw [this]
          exact Classical.choose_spec hex
        have hvi : ∀ y : EuclideanSpace ℝ (Fin d), ∀ w ∈ X,
            inner ℝ (y - proj X y) (w - proj X y) ≤ 0 := by
          intro y
          obtain ⟨hmem, hmin⟩ := hspec y
          have hne : Nonempty X := ⟨⟨_, hmem⟩⟩
          refine (norm_eq_iInf_iff_real_inner_le_zero hXcv hmem).1 ?_
          have hbdd : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin d))‖) :=
            ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
          apply le_antisymm
          · exact le_ciInf (fun w : X => hmin (w : EuclideanSpace ℝ (Fin d)) w.2)
          · exact ciInf_le hbdd (⟨proj X y, hmem⟩ : X)
        have hlem4 : ∀ y Δy : EuclideanSpace ℝ (Fin d),
            energyAt X xs (y + Δy) - energyAt X xs y ≤
              2 * inner ℝ Δy (proj X y - xs) + ‖Δy‖ ^ 2 := by
          have part1 : ∀ y yh : EuclideanSpace ℝ (Fin d),
              ‖proj X y - yh‖ ^ 2 - ‖proj X yh - yh‖ ^ 2 ≤ ‖y - yh‖ ^ 2 := by
            intro y yh
            set a := proj X y
            set b := proj X yh
            have h1 : inner ℝ (y - a) (b - a) ≤ 0 := hvi y b (hspec yh).1
            have h2 : 0 ≤ ‖(a - y) - (b - yh)‖ ^ 2 := sq_nonneg _
            have e1 : a - yh = (a - y) + (y - yh) := by abel
            have e2 : y - yh = (y - a) + (a - b) + (b - yh) := by abel
            rw [e1, @norm_add_sq_real]
            rw [@norm_sub_sq_real] at h2
            have e3 : inner ℝ (a - y) (y - yh) = - ‖a - y‖ ^ 2 + inner ℝ (y - a) (b - a)
                + inner ℝ (a - y) (b - yh) := by
              rw [e2, inner_add_right, inner_add_right]
              have : y - a = -(a - y) := by abel
              have h' : a - b = -(b - a) := by abel
              rw [this, h']
              simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]
            rw [e3]
            linarith [h1, h2]
          intro y Δy
          have key := part1 y (y + Δy)
          unfold energyAt
          have hn : y - (y + Δy) = -Δy := by abel
          rw [hn, norm_neg] at key
          set a := proj X y
          set a' := proj X (y + Δy)
          have ea : ‖a - (y + Δy)‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a (y + Δy) + ‖y + Δy‖ ^ 2 :=
            norm_sub_sq_real _ _
          have ea' : ‖a' - (y + Δy)‖ ^ 2 = ‖a'‖ ^ 2 - 2 * inner ℝ a' (y + Δy) + ‖y + Δy‖ ^ 2 :=
            norm_sub_sq_real _ _
          rw [ea, ea'] at key
          simp only [inner_add_right] at key
          simp only [inner_sub_right, inner_add_left]
          rw [real_inner_comm y a, real_inner_comm Δy a, real_inner_comm y a', real_inner_comm Δy a'] at key
          linarith
        have hxsX : xs ∈ X := hxs.1
        -- energy nonneg
        have hEnn : ∀ y, 0 ≤ energyAt X xs y := by
          intro y
          have h1 := (hspec y).2 xs hxsX
          have h2 : ‖y - proj X y‖ ^ 2 ≤ ‖y - xs‖ ^ 2 := by gcongr
          have e : energyAt X xs y = ‖y - xs‖ ^ 2 - ‖y - proj X y‖ ^ 2 := by
            unfold energyAt
            rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
            ring
          linarith
        -- nonexpansive
        have hne : ∀ y y', ‖proj X y - proj X y'‖ ≤ ‖y - y'‖ := by
          intro y y'
          set a := proj X y
          set b := proj X y'
          have h1 : inner ℝ (y - a) (b - a) ≤ 0 := hvi y b (hspec y').1
          have h2 : inner ℝ (y' - b) (a - b) ≤ 0 := hvi y' a (hspec y).1
          have h3 : ‖a - b‖ ^ 2 ≤ inner ℝ (y - y') (a - b) := by
            have : inner ℝ (y - y') (a - b) - ‖a - b‖ ^ 2
                = - inner ℝ (y - a) (b - a) - inner ℝ (y' - b) (a - b) := by
              rw [← real_inner_self_eq_norm_sq]
              have e1 : b - a = -(a - b) := by abel
              rw [e1, inner_neg_right]
              simp only [inner_sub_left]
              ring
            linarith
          have h4 := real_inner_le_norm (y - y') (a - b)
          by_cases h0 : ‖a - b‖ = 0
          · rw [h0]; exact norm_nonneg _
          · have hp : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have h5 : ‖a - b‖ * ‖a - b‖ ≤ ‖y - y'‖ * ‖a - b‖ := by rw [← sq]; linarith
            exact le_of_mul_le_mul_right h5 hp
        -- constants
        obtain ⟨L, hL⟩ := hA1.lipschitz
        have hgc : ContinuousOn g X := hL.continuousOn
        obtain ⟨G0, hG0⟩ := hXc.exists_bound_of_continuousOn hgc
        set G := max G0 0 with hGdef
        have hG : ∀ x ∈ X, ‖g x‖ ≤ G := fun x hx => (hG0 x hx).trans (le_max_left _ _)
        have hG0' : 0 ≤ G := le_max_right _ _
        obtain ⟨Dm0, hDm0⟩ := hXc.isBounded.subset_closedBall xs
        set Dm := max Dm0 0 with hDmdef
        have hDm : ∀ x ∈ X, ‖x - xs‖ ≤ Dm := by
          intro x hx
          have := hDm0 hx
          rw [Metric.mem_closedBall, dist_eq_norm] at this
          exact this.trans (le_max_left _ _)
        have hDm0' : 0 ≤ Dm := le_max_right _ _
        set x : ℕ → EuclideanSpace ℝ (Fin d) := fun n => proj X (y n) with hxdef
        have hxX : ∀ n, x n ∈ X := fun n => (hspec _).1
        have hstep : ∀ n, y (n+1) - y n = -(α (n+1) • g (x (s n))) := by
          intro n; rw [hy.2 n]; simp [hxdef, hgdef, sub_eq_add_neg]
        have hstepn : ∀ n, ‖y (n+1) - y n‖ ≤ G * α (n+1) := by
          intro n; rw [hstep n, norm_neg, norm_smul, Real.norm_of_nonneg (hαpos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hG _ (hxX _)) (hαpos _).le
        have hdrift : ∀ m n, m ≤ n → ‖y n - y m‖ ≤ G * ∑ r ∈ Finset.Ico m n, α (r+1) := by
          intro m n hmn
          induction n, hmn using Nat.le_induction with
          | base => simp
          | succ n hmn ih =>
            rw [Finset.sum_Ico_succ_top hmn, mul_add]
            calc ‖y (n+1) - y m‖ = ‖(y n - y m) + (y (n+1) - y n)‖ := by congr 1; abel
              _ ≤ ‖y n - y m‖ + ‖y (n+1) - y n‖ := norm_add_le _ _
              _ ≤ _ := add_le_add ih (hstepn n)
        -- psi
        set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => inner ℝ (g z) (z - xs) with hψdef
        have hψint : ∀ z ∈ X, ∫ ξ, inner ℝ (stochGrad F z ξ) (z - xs) ∂μ = ψ z := by
          intro z hz
          have hi : Integrable (stochGrad F z) μ := (hA1.memLp z hz).integrable (by norm_num)
          have : ∫ ξ, inner ℝ (stochGrad F z ξ) (z - xs) ∂μ
              = ∫ ξ, inner ℝ (z - xs) (stochGrad F z ξ) ∂μ := by
            congr 1; ext ξ; exact real_inner_comm _ _
          rw [this, integral_inner hi, real_inner_comm]; rfl
        have hψnn : ∀ z ∈ X, 0 ≤ ψ z := fun z hz => by
          rw [← hψint z hz]; exact (hA3 xs hxs z hz).1
        have hψzero : ∀ z ∈ X, ψ z = 0 → z ∈ Xs := fun z hz h0 =>
          (hA3 xs hxs z hz).2 (by rw [hψint z hz]; exact h0)
        have hψc : ContinuousOn ψ X := by
          have : ContinuousOn (fun z => z - xs) X := by fun_prop
          exact hgc.inner this
        set C : ℝ := 2 * L * Dm * G with hCdef
        have hC : 0 ≤ C := by positivity
        have hdelnn : ∀ n, 0 ≤ delaySum α s n := fun n =>
          mul_nonneg (hαpos _).le (Finset.sum_nonneg fun r _ => (hαpos _).le)
        have hErec : ∀ n, energyAt X xs (y (n+1)) ≤ energyAt X xs (y n) - 2 * (α (n+1) * ψ (x n))
            + (C * delaySum α s n + G ^ 2 * α (n+1) ^ 2) := by
          intro n
          have h := hlem4 (y n) (-(α (n+1) • g (x (s n))))
          have hy' : y n + -(α (n+1) • g (x (s n))) = y (n+1) := by rw [← hstep n]; abel
          rw [hy'] at h
          have hin : inner ℝ (-(α (n+1) • g (x (s n)))) (proj X (y n) - xs)
              = -(α (n+1) * inner ℝ (g (x (s n))) (x n - xs)) := by
            rw [inner_neg_left, real_inner_smul_left]
          have hnorm : ‖-(α (n+1) • g (x (s n)))‖ ^ 2 ≤ G ^ 2 * α (n+1) ^ 2 := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (hαpos _).le, mul_pow, mul_comm]
            have := hG _ (hxX (s n))
            gcongr
          have hlip : ‖g (x n) - g (x (s n))‖ ≤ L * (G * ∑ r ∈ Finset.Ico (s n) n, α (r+1)) := by
            have h1 := hL.dist_le_mul (x n) (hxX n) (x (s n)) (hxX _)
            rw [dist_eq_norm, dist_eq_norm] at h1
            have h2 : ‖x n - x (s n)‖ ≤ G * ∑ r ∈ Finset.Ico (s n) n, α (r+1) :=
              (hne _ _).trans (hdrift _ _ (hsle n))
            calc ‖g (x n) - g (x (s n))‖ ≤ L * ‖x n - x (s n)‖ := h1
              _ ≤ _ := by gcongr
          have hb : ψ (x n) - L * Dm * G * ∑ r ∈ Finset.Ico (s n) n, α (r+1)
              ≤ inner ℝ (g (x (s n))) (x n - xs) := by
            have h1 := real_inner_le_norm (g (x n) - g (x (s n))) (x n - xs)
            have h2 : ‖g (x n) - g (x (s n))‖ * ‖x n - xs‖
                ≤ (L * (G * ∑ r ∈ Finset.Ico (s n) n, α (r+1))) * Dm :=
              mul_le_mul hlip (hDm _ (hxX n)) (norm_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg L) (mul_nonneg hG0' (Finset.sum_nonneg fun r _ => (hαpos _).le)))
            have h3 : inner ℝ (g (x n) - g (x (s n))) (x n - xs)
                = ψ (x n) - inner ℝ (g (x (s n))) (x n - xs) := by
              rw [inner_sub_left]
            linarith
          have hds : delaySum α s n = α (n+1) * ∑ r ∈ Finset.Ico (s n) n, α (r+1) := rfl
          have hαn := (hαpos (n+1)).le
          have := mul_le_mul_of_nonneg_left hb hαn
          rw [hds]
          change energyAt X xs (y (n + 1)) - energyAt X xs (y n) ≤
            2 * inner ℝ (-(α (n + 1) • g (x (s n)))) (proj X (y n) - xs) + _ at h
          rw [hin] at h
          rw [hCdef]
          linarith
        set b : ℕ → ℝ := fun n => C * delaySum α s n + G ^ 2 * α (n+1) ^ 2 with hbdef
        have hbsum : Summable b := (hdel.mul_left C).add (hsq.mul_left (G ^ 2))
        have hbnn : ∀ n, 0 ≤ b n := fun n =>
          add_nonneg (mul_nonneg hC (hdelnn n)) (by positivity)
        set a : ℕ → ℝ := fun n => α (n+1) * ψ (x n) with hadef
        have hann : ∀ n, 0 ≤ a n := fun n => mul_nonneg (hαpos _).le (hψnn _ (hxX n))
        have hpart : ∀ N, energyAt X xs (y N) + 2 * ∑ n ∈ Finset.range N, a n
            ≤ energyAt X xs (y 0) + ∑ n ∈ Finset.range N, b n := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have := hErec N
            linarith
        have hasum : Summable a := by
          refine summable_of_sum_range_le hann (c := (energyAt X xs (y 0) + ∑' n, b n) / 2) ?_
          intro N
          have h1 := hpart N
          have h2 := hbsum.sum_le_tsum (Finset.range N) (fun i _ => hbnn i)
          have h3 := hEnn (y N)
          linarith
        have hδ : ∀ η > 0, ∃ δ > 0, ∀ z ∈ X, η ≤ Metric.infDist z Xs → δ ≤ ψ z := by
          intro η hη
          set K := X ∩ {z | η ≤ Metric.infDist z Xs}
          have hK : IsCompact K :=
            hXc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine ⟨1, one_pos, fun z hz hz' => ?_⟩
            have : z ∈ K := ⟨hz, hz'⟩
            rw [hKe] at this; exact absurd this (Set.notMem_empty _)
          · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKne (hψc.mono Set.inter_subset_left)
            refine ⟨ψ z0, ?_, fun z hz hz' => hmin ⟨hz, hz'⟩⟩
            rcases (hψnn z0 hz0.1).lt_or_eq with h | h
            · exact h
            · exfalso
              have hm := hψzero z0 hz0.1 h.symm
              have := hz0.2
              simp only [Set.mem_setOf_eq, Metric.infDist_zero_of_mem hm] at this
              linarith
        have hxmove : ∀ m, Metric.infDist (x (m+1)) Xs ≤ Metric.infDist (x m) Xs + G * α (m+1) := by
          intro m
          have h1 := Metric.infDist_le_infDist_add_dist (s := Xs) (x := x (m+1)) (y := x m)
          rw [dist_eq_norm] at h1
          have h2 : ‖x (m+1) - x m‖ ≤ G * α (m+1) := (hne _ _).trans (hstepn m)
          linarith
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδpos, hδψ⟩ := hδ (ε/2) (by linarith)
        set G' := G + 1 with hG'def
        have hG'pos : 0 < G' := by linarith
        set η := δ * ε / (4 * G') with hηdef
        have hη : 0 < η := by positivity
        obtain ⟨N1, hN1⟩ : ∃ N1, ∀ n1 m, N1 ≤ n1 → n1 ≤ m → ∑ j ∈ Finset.Ico n1 m, a j < η := by
          have ht := hasum.hasSum.tendsto_sum_nat
          have hev := (tendsto_order.1 ht).1 (∑' n, a n - η) (by linarith)
          obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
          refine ⟨N1, fun n1 m h1 h2 => ?_⟩
          rw [Finset.sum_Ico_eq_sub _ h2]
          have := hN1 n1 h1
          have := hasum.sum_le_tsum (Finset.range m) (fun i _ => hann i)
          linarith
        obtain ⟨N2, hN2⟩ : ∃ N2, ∀ n ≥ N2, G * α (n+1) < ε / 4 := by
          have ht := hsq.tendsto_atTop_zero
          have hev := (tendsto_order.1 ht).2 ((ε / (4 * G')) ^ 2) (by positivity)
          obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
          refine ⟨N2, fun n hn => ?_⟩
          have h1 := hN2 n hn
          have h2 : α (n+1) < ε / (4 * G') := by
            by_contra hc
            push_neg at hc
            have : (ε / (4 * G')) ^ 2 ≤ α (n+1) ^ 2 := by
              have : 0 ≤ ε / (4 * G') := by positivity
              gcongr
            linarith
          have h3 : G * α (n+1) ≤ G' * α (n+1) := by
            have := (hαpos (n+1)).le; rw [hG'def, add_mul, one_mul]; linarith
          have h4 : G' * α (n+1) < G' * (ε / (4 * G')) := mul_lt_mul_of_pos_left h2 hG'pos
          have h5 : G' * (ε / (4 * G')) = ε / 4 := by field_simp
          linarith
        set N3 := max N1 N2
        obtain ⟨n1, hn1, hn1d⟩ : ∃ n1 ≥ N3, Metric.infDist (x n1) Xs < ε / 2 := by
          by_contra hc
          push_neg at hc
          apply hdiv
          refine (summable_nat_add_iff N3).mp ?_
          have hs2 : Summable (fun n => a (n + N3) / δ) :=
            ((summable_nat_add_iff (f := a) N3).mpr hasum).div_const δ
          refine Summable.of_nonneg_of_le (fun n => (hαpos _).le) (fun n => ?_) hs2
          have h1 := hδψ (x (n + N3)) (hxX _) (hc (n + N3) (by omega))
          have h2 := hαpos (n + N3 + 1)
          rw [le_div_iff₀ hδpos]
          show α (n + N3 + 1) * δ ≤ α (n + N3 + 1) * ψ (x (n + N3))
          exact mul_le_mul_of_nonneg_left h1 h2.le
        have hinv : ∀ m, n1 ≤ m →
            Metric.infDist (x m) Xs - (G' / δ) * ∑ j ∈ Finset.Ico n1 m, a j < 3 * ε / 4 := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => rw [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]; linarith
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top hm]
            have hmv := hxmove m
            have hsumnn : 0 ≤ ∑ j ∈ Finset.Ico n1 m, a j := Finset.sum_nonneg fun j _ => hann j
            have hGd : 0 ≤ G' / δ := by positivity
            by_cases hc : ε / 2 ≤ Metric.infDist (x m) Xs
            · have h1 := hδψ (x m) (hxX m) hc
              have h2 : G * α (m+1) ≤ (G' / δ) * a m := by
                have hα := (hαpos (m+1)).le
                have e : (G' / δ) * a m = G' * α (m+1) * (ψ (x m) / δ) := by
                  simp only [hadef]; ring
                rw [e]
                have : 1 ≤ ψ (x m) / δ := (one_le_div hδpos).2 h1
                have h5 := mul_le_mul_of_nonneg_left this (mul_nonneg hG'pos.le hα)
                have h6 : G * α (m+1) ≤ G' * α (m+1) := by rw [hG'def, add_mul, one_mul]; linarith
                linarith
              rw [mul_add]; linarith
            · push_neg at hc
              have h3 := hN2 m (by omega)
              have h4 : 0 ≤ (G' / δ) * (∑ j ∈ Finset.Ico n1 m, a j + a m) :=
                mul_nonneg hGd (add_nonneg hsumnn (hann m))
              linarith
        refine ⟨n1, fun m hm => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        have h1 := hinv m hm
        have h2 := hN1 n1 m (le_trans (le_max_left _ _) hn1) hm
        have h3 : (G' / δ) * ∑ j ∈ Finset.Ico n1 m, a j < (G' / δ) * η :=
          mul_lt_mul_of_pos_left h2 (by positivity)
        have h4 : (G' / δ) * η = ε / 4 := by rw [hηdef]; field_simp
        show Metric.infDist (x m) Xs < ε
        linarith
