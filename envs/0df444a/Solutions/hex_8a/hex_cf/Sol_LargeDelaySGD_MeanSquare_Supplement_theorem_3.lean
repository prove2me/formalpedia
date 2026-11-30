-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:20:50.877807+00:00
-- url     : https://prove2.me/submissions/9f0e6b8f-9793-4874-90f7-d4f41f47ebd2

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
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ → Ω → Ξ) (hω : IIDNoise P μ ω)
    (Y₀ : EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hY : IsLazyDASGD F X α s ω Y₀ Y) :
    ∀ᵐ a ∂P,
      Tendsto (fun n => Metric.infDist (proj X (Y n a)) (solutionSet F μ X)) atTop (𝓝 0) := by
        classical
        rcases (solutionSet F μ X).eq_empty_or_nonempty with hE | hNE
        · refine Filter.Eventually.of_forall fun a => ?_
          simp only [hE, Metric.infDist_empty]
          exact tendsto_const_nhds
        have hXcl : IsClosed X := hXc.isClosed
        have hproj_spec : ∀ y, proj X y ∈ X ∧ ∀ z ∈ X, ‖y - proj X y‖ ≤ ‖y - z‖ := by
          intro y
          have hex : ∃ p ∈ X, ∀ z ∈ X, ‖y - p‖ ≤ ‖y - z‖ := by
            obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
              (continuous_const.sub continuous_id).norm.continuousOn
            exact ⟨p, hp, fun z hz => hmin hz⟩
          simp only [proj, SolodovSvaiterVI.Alg21.projOnto, dif_pos hex]
          exact Classical.choose_spec hex
        have hproj_vi : ∀ y, ∀ z ∈ X, inner ℝ (y - proj X y) (z - proj X y) ≤ 0 := by
          intro y
          have hp := hproj_spec y
          have : Nonempty X := ⟨⟨_, hp.1⟩⟩
          refine (norm_eq_iInf_iff_real_inner_le_zero hXcv hp.1).1 ?_
          apply le_antisymm
          · exact le_ciInf fun w => hp.2 w w.2
          · have hb : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin d))‖) :=
              ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩
            have := ciInf_le hb (⟨proj X y, hp.1⟩ : X)
            exact this
        have henergy_lb : ∀ xs ∈ X, ∀ y, ‖proj X y - xs‖ ^ 2 ≤ energyAt X xs y := by
          intro xs hxs y
          have h := hproj_vi y xs hxs
          unfold energyAt
          have e1 : ‖proj X y - xs‖ ^ 2 = ‖proj X y‖ ^ 2 - 2 * inner ℝ (proj X y) xs + ‖xs‖ ^ 2 :=
            norm_sub_sq_real _ _
          have e2 : inner ℝ (y - proj X y) (xs - proj X y) = inner ℝ y xs - inner ℝ y (proj X y)
              - inner ℝ (proj X y) xs + ‖proj X y‖ ^ 2 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]; ring
          rw [inner_sub_right]
          nlinarith
        have henergy_step : ∀ xs y v, energyAt X xs (y - v) ≤
            energyAt X xs y - 2 * inner ℝ v (proj X y - xs) + ‖v‖ ^ 2 := by
          intro xs y v
          have h := hproj_vi y (proj X (y - v)) (hproj_spec (y - v)).1
          set p := proj X y
          set p' := proj X (y - v)
          unfold energyAt
          have hsq : 0 ≤ ‖(p' - p) + v‖ ^ 2 := sq_nonneg _
          rw [norm_add_sq_real] at hsq
          have e3 : ‖p' - p‖ ^ 2 = ‖p'‖ ^ 2 - 2 * inner ℝ p' p + ‖p‖ ^ 2 := norm_sub_sq_real _ _
          simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at h hsq ⊢
          rw [real_inner_comm p p', real_inner_comm v p', real_inner_comm v p] at *
          nlinarith
        have hproj_lip : ∀ y z, ‖proj X y - proj X z‖ ≤ ‖y - z‖ := by
          intro y z
          have h1 := hproj_vi y (proj X z) (hproj_spec z).1
          have h2 := hproj_vi z (proj X y) (hproj_spec y).1
          have key : ‖proj X y - proj X z‖ ^ 2 ≤ inner ℝ (y - z) (proj X y - proj X z) := by
            have e : inner ℝ (y - z) (proj X y - proj X z) - ‖proj X y - proj X z‖ ^ 2 =
                -(inner ℝ (y - proj X y) (proj X z - proj X y)) -
                  inner ℝ (z - proj X z) (proj X y - proj X z) := by
              rw [← real_inner_self_eq_norm_sq]
              simp only [inner_sub_left, inner_sub_right]
              ring
            linarith
          have h3 := real_inner_le_norm (y - z) (proj X y - proj X z)
          rcases eq_or_lt_of_le (norm_nonneg (proj X y - proj X z)) with h0 | h0
          · rw [← h0]; exact norm_nonneg _
          · nlinarith
        have hα_pos : ∀ n, 0 < α n := hA2.1
        have hproj_cont : Continuous (proj X) := by
          refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun y z => ?_)
          simp only [NNReal.coe_one, one_mul, dist_eq_norm]; exact hproj_lip y z
        have hproj_meas : Measurable (proj X) := hproj_cont.measurable
        have hrec : ∀ xs n a, energyAt X xs (Y (n + 1) a) ≤ energyAt X xs (Y n a)
            - 2 * α (n + 1) * inner ℝ (stochGrad F (proj X (Y (s n) a)) (ω (n + 1) a))
                (proj X (Y n a) - xs)
            + α (n + 1) ^ 2 * ‖stochGrad F (proj X (Y (s n) a)) (ω (n + 1) a)‖ ^ 2 := by
          intro xs n a
          have h := henergy_step xs (Y n a)
            (α (n + 1) • stochGrad F (proj X (Y (s n) a)) (ω (n + 1) a))
          rw [hY.2 n a]
          rw [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
          linarith
        have henergy_nonneg : ∀ xs ∈ X, ∀ y, 0 ≤ energyAt X xs y := fun xs hxs y =>
          le_trans (sq_nonneg _) (henergy_lb xs hxs y)
        have hmean_inner : ∀ x ∈ X, ∀ v, ∫ ξ, inner ℝ (stochGrad F x ξ) v ∂μ = inner ℝ (meanGrad F μ x) v := by
          intro x hx v
          have hint : Integrable (stochGrad F x) μ := (hA1.memLp x hx).integrable one_le_two
          have e : ∀ ξ, inner ℝ (stochGrad F x ξ) v = inner ℝ v (stochGrad F x ξ) :=
            fun ξ => real_inner_comm _ _
          rw [show (fun ξ => inner ℝ (stochGrad F x ξ) v) = fun ξ => inner ℝ v (stochGrad F x ξ)
            from funext e, real_inner_comm]
          unfold meanGrad
          exact integral_inner hint v
        have hVC : ∀ xs ∈ solutionSet F μ X, ∀ x ∈ X, 0 ≤ inner ℝ (meanGrad F μ x) (x - xs) ∧
            (inner ℝ (meanGrad F μ x) (x - xs) = 0 → x ∈ solutionSet F μ X) := by
          intro xs hxs x hx
          rw [← hmean_inner x hx]
          exact hA3 xs hxs x hx
        have hsum : Summable (fun n => α (n+1)^2) ∧ ¬ Summable (fun n => α (n+1)) ∧
            Summable (delaySum α s) := by
          set_option maxHeartbeats 8000000 in
          focus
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
                      change L3 _ = L3 _
                      apply congrArg L3
                      push_cast
                      ring
                    have e0 : L n = L3 (((n+N0 : ℕ):ℝ) + 1) := by
                      change L3 _ = L3 _
                      apply congrArg L3
                      push_cast
                      ring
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
        have hα0 : Tendsto (fun n => α (n+1)) atTop (𝓝 0) := by
          have hh := hsq.tendsto_atTop_zero.sqrt
          simpa only [Real.sqrt_sq (hα_pos _).le, Real.sqrt_zero] using hh
        obtain ⟨xs, hxs⟩ := hNE
        have hxsX : xs ∈ X := hxs.1
        let ℱ : Filtration ℕ (‹MeasurableSpace Ω›) :=
          { seq := fun n => ⨆ j ∈ Set.Iic n, MeasurableSpace.comap (ω j) inferInstance
            mono' := by
              intro m n hmn
              exact biSup_mono (fun j hj => le_trans (Set.mem_Iic.1 hj) hmn)
            le' := by
              intro n
              exact iSup₂_le (fun j _ => (hω.measurable j).comap_le) }
        have hωm : ∀ n, Measurable[ℱ n] (ω n) := by
          intro n
          exact (comap_measurable (ω n)).mono (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic n) =>
            MeasurableSpace.comap (ω j) inferInstance) n (Set.mem_Iic.2 le_rfl)) le_rfl
        have hYm : ∀ n, Measurable[ℱ n] (Y n) := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            cases n with
            | zero =>
              have : Y 0 = fun _ => Y₀ := funext hY.1
              rw [this]; exact measurable_const
            | succ n =>
              have hsn := hA2.2.1 n
              have hYn := (ih n (by omega)).mono (ℱ.mono (Nat.le_succ n)) le_rfl
              have hYs := (ih (s n) (by omega)).mono (ℱ.mono (by omega : s n ≤ n + 1)) le_rfl
              have hZ := hproj_meas.comp hYs
              have h1 : Measurable[ℱ (n + 1)]
                  (fun a => ((⟨proj X (Y (s n) a), (hproj_spec _).1⟩ : X), ω (n + 1) a)) :=
                hZ.subtype_mk.prodMk (hωm (n + 1))
              have hg := hA1.measurable_grad.comp h1
              have : Y (n + 1) = fun a => Y n a - α (n + 1) •
                  stochGrad F (proj X (Y (s n) a)) (ω (n + 1) a) := funext (hY.2 n)
              rw [this]; exact hYn.sub (hg.const_smul (α (n + 1)))
        let Z : ℕ → Ω → X := fun k a => ⟨proj X (Y (s k) a), (hproj_spec _).1⟩
        have hZm : ∀ k, Measurable[ℱ k] (Z k) := fun k =>
          (hproj_meas.comp ((hYm (s k)).mono (ℱ.mono (hA2.2.1 k)) le_rfl)).subtype_mk
        have hZm' : ∀ k, Measurable (Z k) := fun k => (hZm k).mono (ℱ.le k) le_rfl
        have hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (ω (k + 1)) inferInstance) P := by
          intro k
          have := indep_iSup_of_disjoint (fun j => (hω.measurable j).comap_le)
            ((iIndepFun_iff_iIndep _ _ _).1 hω.indep) (S := Set.Iic k) (T := {k + 1})
            (by simp [Set.disjoint_singleton_right])
          simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using this
        have hlaw : ∀ k, P.map (fun a => (Z k a, ω (k + 1) a)) = (P.map (Z k)).prod μ := by
          intro k
          have hind : IndepFun (Z k) (ω (k + 1)) P := by
            rw [IndepFun_iff_Indep]
            exact indep_of_indep_of_le_left (hindep k) (hZm k).comap_le
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hZm' k).aemeasurable
            (hω.measurable _).aemeasurable).1 hind, hω.law]
        have hobs : ∀ (H : X × Ξ → ℝ), Measurable H →
            (∀ z : X, Integrable (fun ξ => H (z, ξ)) μ) →
            (∀ z : X, ∫ ξ, H (z, ξ) ∂μ = 0) →
            (∀ z : X, Integrable (fun ξ => H (z, ξ) ^ 2) μ) →
            (∃ C : ℝ, 0 ≤ C ∧ ∀ z : X, ∫ ξ, H (z, ξ) ^ 2 ∂μ ≤ C) →
            ∀ᵐ a ∂P, ∃ c : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n,
              α (k + 1) * H (Z k a, ω (k + 1) a)) atTop (𝓝 c) := by
          intro H hHm hHi hH0 hH2i hHC
          obtain ⟨C, hC0, hHC⟩ := hHC
          let D : ℕ → Ω → ℝ := fun k a => α (k + 1) * H (Z k a, ω (k + 1) a)
          let M : ℕ → Ω → ℝ := fun n a => ∑ k ∈ Finset.range n, D k a
          have hDm : ∀ k, Measurable[ℱ (k + 1)] (D k) := fun k =>
            (hHm.comp (((hZm k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hωm _))).const_mul _
          have hHabs : ∀ z : X, ∫ ξ, |H (z, ξ)| ∂μ ≤ 1 + C := by
            intro z
            calc _ ≤ ∫ ξ, (1 + H (z, ξ)^2) ∂μ := by
                  refine integral_mono (hHi z).abs ((integrable_const _).add (hH2i z)) fun ξ => ?_
                  nlinarith [sq_nonneg (|H (z, ξ)| - 1), sq_abs (H (z, ξ))]
              _ ≤ 1 + C := by
                  rw [integral_add (integrable_const _) (hH2i z)]
                  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
                  linarith [hHC z]
          have hcore : ∀ k (T : Ω → ℝ), Measurable[ℱ k] T → Integrable T P →
              Integrable (fun a => T a * D k a) P ∧ ∫ a, T a * D k a ∂P = 0 := by
            intro k T hT hTi
            let V : Ω → X × ℝ := fun a => (Z k a, T a)
            have hVm : Measurable[ℱ k] V := (hZm k).prodMk hT
            have hVm' : Measurable V := hVm.mono (ℱ.le k) le_rfl
            have hVind : IndepFun V (ω (k + 1)) P := by
              rw [IndepFun_iff_Indep]
              exact indep_of_indep_of_le_left (hindep k) hVm.comap_le
            have hlawV : P.map (fun a => (V a, ω (k + 1) a)) = (P.map V).prod μ := by
              rw [(indepFun_iff_map_prod_eq_prod_map_map hVm'.aemeasurable
                (hω.measurable _).aemeasurable).1 hVind, hω.law]
            let φ : (X × ℝ) × Ξ → ℝ := fun p => p.1.2 * (α (k + 1) * H (p.1.1, p.2))
            have hφm : Measurable φ :=
              (measurable_snd.comp measurable_fst).mul
                ((hHm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).const_mul _)
            have hφint : Integrable φ ((P.map V).prod μ) := by
              rw [integrable_prod_iff hφm.aestronglyMeasurable]
              constructor
              · exact Eventually.of_forall fun v => ((hHi v.1).const_mul (α (k + 1))).const_mul v.2
              · have hTV : Integrable (fun v : X × ℝ => |v.2| * (|α (k + 1)| * (1 + C))) (P.map V) :=
                  ((integrable_map_measure (measurable_snd.norm).aestronglyMeasurable
                    hVm'.aemeasurable).2 hTi.norm).mul_const _
                refine Integrable.mono' hTV
                  (hφm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
                  (Eventually.of_forall fun v => ?_)
                rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                simp only [φ, norm_mul, Real.norm_eq_abs]
                rw [integral_const_mul, integral_const_mul]
                gcongr
                exact hHabs v.1
            have hφ0 : ∀ v, ∫ ξ, φ (v, ξ) ∂μ = 0 := by
              intro v
              simp only [φ]
              rw [integral_const_mul, integral_const_mul, hH0 v.1]; simp
            have hpm : Measurable (fun a => (V a, ω (k + 1) a)) := hVm'.prodMk (hω.measurable _)
            have heq : (fun a => T a * D k a) = φ ∘ (fun a => (V a, ω (k + 1) a)) := rfl
            rw [heq]
            constructor
            · rw [← hlawV] at hφint
              exact hφint.comp_measurable hpm
            · show ∫ a, φ (V a, ω (k + 1) a) ∂P = 0
              rw [← integral_map hpm.aemeasurable hφm.aestronglyMeasurable, hlawV, integral_prod _ hφint]
              simp [hφ0]
          have hDint : ∀ k, Integrable (D k) P := by
            intro k
            simpa using (hcore k (fun _ => 1) measurable_const (integrable_const _)).1
          have hDmart : ∀ k A, MeasurableSet[ℱ k] A → ∫ a in A, D k a ∂P = 0 := by
            intro k A hA
            have hTm : Measurable[ℱ k] (A.indicator (fun _ : Ω => (1 : ℝ))) :=
              Measurable.indicator measurable_const hA
            have h := (hcore k (A.indicator (fun _ => (1 : ℝ))) hTm
              ((integrable_const (1 : ℝ)).indicator (ℱ.le k _ hA))).2
            rw [← h, ← integral_indicator (ℱ.le k _ hA)]
            congr 1; ext a
            by_cases ha : a ∈ A <;> simp [ha]
          have hMm : ∀ n, Measurable[ℱ n] (M n) := fun n => Finset.measurable_sum _ fun k hk =>
            (hDm k).mono (ℱ.mono (Finset.mem_range.1 hk)) le_rfl
          have hMint : ∀ n, Integrable (M n) P := fun n => integrable_finsetSum _ fun k _ => hDint k
          have hmart : Martingale M ℱ P := by
            refine martingale_of_setIntegral_eq_succ (fun n => (hMm n).stronglyMeasurable) hMint ?_
            intro n A hA
            simp only [M, Finset.sum_range_succ]
            rw [integral_add (integrable_finsetSum _ fun k _ => (hDint k).integrableOn)
              (hDint n).integrableOn, hDmart n A hA, add_zero]
          have hsqk : ∀ k, Integrable (fun a => D k a ^ 2) P ∧
              ∫ a, D k a ^ 2 ∂P ≤ α (k + 1) ^ 2 * C := by
            intro k
            let ψ : X × Ξ → ℝ := fun p => (α (k + 1) * H p) ^ 2
            have hψm : Measurable ψ := (hHm.const_mul _).pow_const 2
            have hψi : ∀ z : X, Integrable (fun ξ => ψ (z, ξ)) μ := fun z => by
              simp only [ψ, mul_pow]
              exact (hH2i z).const_mul _
            have hψI : ∀ z : X, ∫ ξ, ψ (z, ξ) ∂μ ≤ α (k + 1) ^ 2 * C := by
              intro z
              simp only [ψ, mul_pow, integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hHC z) (sq_nonneg _)
            have hψint : Integrable ψ ((P.map (Z k)).prod μ) := by
              rw [integrable_prod_iff hψm.aestronglyMeasurable]
              refine ⟨Eventually.of_forall fun z => hψi z, ?_⟩
              refine Integrable.mono' (integrable_const (α (k + 1) ^ 2 * C))
                (hψm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
                (Eventually.of_forall fun z => ?_)
              have : ∫ ξ, ‖ψ (z, ξ)‖ ∂μ = ∫ ξ, ψ (z, ξ) ∂μ :=
                integral_congr_ae (Eventually.of_forall fun ξ => Real.norm_of_nonneg (sq_nonneg _))
              rw [this, Real.norm_of_nonneg (integral_nonneg fun ξ => sq_nonneg _)]
              exact hψI z
            have hpm : Measurable (fun a => (Z k a, ω (k + 1) a)) := (hZm' k).prodMk (hω.measurable _)
            have heq : (fun a => D k a ^ 2) = ψ ∘ (fun a => (Z k a, ω (k + 1) a)) := rfl
            rw [heq]
            constructor
            · rw [← hlaw k] at hψint
              exact hψint.comp_measurable hpm
            · show ∫ a, ψ (Z k a, ω (k + 1) a) ∂P ≤ _
              rw [← integral_map hpm.aemeasurable hψm.aestronglyMeasurable, hlaw k, integral_prod _ hψint]
              have : IsProbabilityMeasure (P.map (Z k)) := Measure.isProbabilityMeasure_map (hZm' k).aemeasurable
              refine (integral_mono hψint.integral_prod_left (integrable_const _) hψI).trans ?_
              simp
          have hM2 : ∀ n, Integrable (fun a => M n a ^ 2) P ∧
              ∫ a, M n a ^ 2 ∂P ≤ C * ∑ k ∈ Finset.range n, α (k + 1) ^ 2 := by
            intro n
            induction n with
            | zero => simp [M]
            | succ n ih =>
              have hc := hcore n (M n) (hMm n) (hMint n)
              have hexp : (fun a => M (n + 1) a ^ 2) =
                  fun a => M n a ^ 2 + 2 * (M n a * D n a) + D n a ^ 2 := by
                ext a; simp only [M, Finset.sum_range_succ]; ring
              have hi1 := ih.1.add (hc.1.const_mul 2)
              rw [hexp]
              refine ⟨hi1.add (hsqk n).1, ?_⟩
              rw [integral_add (f := fun a => M n a ^ 2 + 2 * (M n a * D n a)) hi1 (hsqk n).1,
                integral_add (f := fun a => M n a ^ 2) ih.1 (hc.1.const_mul 2), integral_const_mul,
                hc.2, Finset.sum_range_succ, mul_add]
              linarith [ih.2, (hsqk n).2]
          have hS : ∀ n, ∑ k ∈ Finset.range n, α (k + 1) ^ 2 ≤ ∑' k, α (k+1) ^ 2 :=
            fun n => hsq.sum_le_tsum (Finset.range n) (fun k _ => sq_nonneg _)
          have hpos : 0 ≤ 1 + C * ∑' k, α (k+1) ^ 2 := by positivity
          let Rb : ℝ≥0 := ⟨(1 + C * (∑' k, α (k+1)^2)), hpos⟩
          have hR : ∀ n, eLpNorm (M n) 1 P ≤ (Rb : ENNReal) := by
            intro n
            rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hMint n)]
            have h1 : ∫ a, ‖M n a‖ ∂P ≤ ∫ a, (1 + M n a ^ 2) ∂P := by
              refine integral_mono (hMint n).norm ((integrable_const _).add (hM2 n).1) fun a => ?_
              rw [Real.norm_eq_abs]
              nlinarith [sq_nonneg (|M n a| - 1), sq_abs (M n a)]
            rw [integral_add (integrable_const _) (hM2 n).1] at h1
            simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
            have h4 : ∫ a, ‖M n a‖ ∂P ≤ 1 + C * ∑' k, α (k+1) ^ 2 := by
              linarith [mul_le_mul_of_nonneg_left (hS n) hC0, (hM2 n).2]
            exact (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq (by rw [ENNReal.ofReal_eq_coe_nnreal hpos]; rfl))
          exact hmart.submartingale.exists_ae_tendsto_of_bdd hR
        obtain ⟨B₀, hB₀⟩ := hA1.second_moment
        let B := max B₀ 0
        have hB0 : 0 ≤ B := le_max_right _ _
        have hB : ∀ z ∈ X, ∫ ξ, ‖stochGrad F z ξ‖ ^ 2 ∂μ ≤ B :=
          fun z hz => (hB₀ z hz).trans (le_max_left _ _)
        have hgi : ∀ z : X, Integrable (stochGrad F (z : EuclideanSpace ℝ (Fin d))) μ :=
          fun z => (hA1.memLp z z.2).integrable one_le_two
        have hg2i : ∀ z : X, Integrable (fun ξ => ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2) μ := by
          intro z
          simpa using (hA1.memLp z z.2).integrable_norm_rpow'
        have hgn : ∀ z : X, ∫ ξ, ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ∂μ ≤ 1 + B := by
          intro z
          calc _ ≤ ∫ ξ, (1 + ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2) ∂μ := by
                refine integral_mono (hgi z).norm ((integrable_const _).add (hg2i z)) fun ξ => ?_
                nlinarith [sq_nonneg (‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ - 1)]
            _ ≤ 1 + B := by
                rw [integral_add (integrable_const _) (hg2i z)]
                simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
                linarith [hB z z.2]
        have hmn : ∀ z : X, ‖meanGrad F μ (z : EuclideanSpace ℝ (Fin d))‖ ≤ 1 + B :=
          fun z => (norm_integral_le_integral_norm _).trans (hgn z)
        have hmc : Continuous (fun z : X => meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) := by
          obtain ⟨L, hL⟩ := hA1.lipschitz
          exact continuousOn_iff_continuous_domRestrict.1 hL.continuousOn
        let e : X × Ξ → EuclideanSpace ℝ (Fin d) := fun p => stochGrad F p.1 p.2 - meanGrad F μ p.1
        have hem : Measurable e := hA1.measurable_grad.sub (hmc.measurable.comp measurable_fst)
        have hei : ∀ z : X, Integrable (fun ξ => e (z, ξ)) μ := by
          intro z
          change Integrable (fun ξ => stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ - meanGrad F μ z) μ
          exact (hgi z).sub (integrable_const (meanGrad F μ z))
        have he0 : ∀ z : X, ∫ ξ, e (z, ξ) ∂μ = 0 := by
          intro z
          rw [show (fun ξ => e (z, ξ)) = fun ξ => stochGrad F z ξ - meanGrad F μ z from rfl,
            integral_sub (hgi z) (integrable_const _)]
          simp [meanGrad]
        let C := 2 * B + 2 * (1 + B) ^ 2
        have hC0 : 0 ≤ C := by dsimp [C]; positivity
        have he2bd : ∀ z : X, ∀ ξ, ‖e (z, ξ)‖ ^ 2 ≤
            2 * ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2 + 2 * (1 + B) ^ 2 := by
          intro z ξ
          have h1 := norm_sub_le (stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) (meanGrad F μ z)
          have h2 := hmn z
          have h3 := norm_nonneg (stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ)
          have h4 : ‖e (z, ξ)‖ ≤ ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ + (1+B) := by
            exact h1.trans (add_le_add_right h2 _)
          have h5 : ‖e (z, ξ)‖ ^ 2 ≤ (‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ + (1+B))^2 :=
            pow_le_pow_left₀ (norm_nonneg _) h4 2
          nlinarith [sq_nonneg (‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ - (1+B))]
        have he2i : ∀ z : X, Integrable (fun ξ => ‖e (z, ξ)‖ ^ 2) μ := by
          intro z
          refine (((hg2i z).const_mul 2).add (integrable_const (2*(1+B)^2))).mono'
            ((hem.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun ξ => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact he2bd z ξ
        have he2 : ∀ z : X, ∫ ξ, ‖e (z, ξ)‖ ^ 2 ∂μ ≤ C := by
          intro z
          refine (integral_mono (he2i z) (((hg2i z).const_mul 2).add (integrable_const _)) (he2bd z)).trans ?_
          change (∫ ξ, 2 * ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2 + 2 * (1+B)^2 ∂μ) ≤ C
          rw [integral_add ((hg2i z).const_mul 2) (integrable_const _), integral_const_mul]
          simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
          dsimp [C]
          linarith [hB z z.2]
        have hlin : ∀ (v : X → EuclideanSpace ℝ (Fin d)), Measurable v →
            (∃ R : ℝ, 0 ≤ R ∧ ∀ z, ‖v z‖ ≤ R) →
            ∀ᵐ a ∂P, ∃ c : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n,
              α (k + 1) * inner ℝ (e (Z k a, ω (k + 1) a)) (v (Z k a))) atTop (𝓝 c) := by
          intro v hvm hvR
          obtain ⟨R, hR0, hR⟩ := hvR
          let H : X × Ξ → ℝ := fun p => inner ℝ (e p) (v p.1)
          have hHm : Measurable H := hem.inner (hvm.comp measurable_fst)
          have hHbd : ∀ z ξ, H (z, ξ)^2 ≤ R^2 * ‖e (z, ξ)‖ ^ 2 := by
            intro z ξ
            have h1 : |H (z, ξ)| ≤ ‖e (z, ξ)‖ * R :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR z) (norm_nonneg _))
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs, mul_pow, mul_comm] at h2
            exact h2
          have hHi : ∀ z : X, Integrable (fun ξ => H (z, ξ)) μ := by
            intro z
            change Integrable (fun ξ => inner ℝ (e (z, ξ)) (v z)) μ
            exact (hei z).inner_const (v z)
          have hH2i : ∀ z : X, Integrable (fun ξ => H (z, ξ)^2) μ := by
            intro z
            refine ((he2i z).const_mul (R^2)).mono'
              ((hHm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
              (ae_of_all _ fun ξ => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hHbd z ξ
          apply hobs H hHm hHi
          · intro z
            have h1 : ∫ ξ, inner ℝ (e (z, ξ)) (v z) ∂μ = inner ℝ (v z) (∫ ξ, e (z, ξ) ∂μ) := by
              rw [← integral_inner (hei z) (v z)]
              congr 1; funext ξ; exact real_inner_comm _ _
            rw [show (fun ξ => H (z, ξ)) = fun ξ => inner ℝ (e (z, ξ)) (v z) from rfl, h1, he0]
            simp
          · exact hH2i
          · refine ⟨R^2 * C, by positivity, fun z => ?_⟩
            refine (integral_mono (hH2i z) ((he2i z).const_mul (R^2)) (hHbd z)).trans ?_
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (he2 z) (sq_nonneg _)
        let M : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n a => ∑ k ∈ Finset.range n,
          α (k+1) • e (Z k a, ω (k+1) a)
        have hMlim : ∀ᵐ a ∂P, ∃ m : EuclideanSpace ℝ (Fin d), Tendsto (fun n => M n a) atTop (𝓝 m) := by
          have hcoord : ∀ i : Fin d, ∀ᵐ a ∂P, ∃ c : ℝ, Tendsto (fun n => (M n a) i) atTop (𝓝 c) := by
            intro i
            have hh := hlin (fun _ => EuclideanSpace.single i (1:ℝ)) measurable_const
              ⟨‖EuclideanSpace.single i (1:ℝ)‖, norm_nonneg _, fun _ => le_rfl⟩
            filter_upwards [hh] with a ha
            simpa [M, EuclideanSpace.inner_single_right, WithLp.ofLp_sum] using ha
          rw [← ae_all_iff] at hcoord
          filter_upwards [hcoord] with a ha
          choose c hc using ha
          refine ⟨WithLp.toLp 2 c, ?_⟩
          exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto c).comp (tendsto_pi_nhds.2 hc)
        obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ X, ‖z - xs‖ ≤ R := by
          obtain ⟨R, hR⟩ := hXc.isBounded.exists_norm_le
          exact ⟨R + ‖xs‖, fun z hz => (norm_sub_le _ _).trans (by linarith [hR z hz])⟩
        have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR xs hxsX)
        have hNlim : ∀ᵐ a ∂P, ∃ c : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n,
            α (k+1) * inner ℝ (e (Z k a, ω (k+1) a)) ((Z k a : EuclideanSpace ℝ (Fin d)) - xs)) atTop (𝓝 c) :=
          hlin (fun z => (z : EuclideanSpace ℝ (Fin d)) - xs) (measurable_subtype_coe.sub_const _)
            ⟨R, hR0, fun z => hR z z.2⟩
        let G : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k a => stochGrad F (Z k a) (ω (k+1) a)
        have hGB : ∀ k, Integrable (fun a => ‖G k a‖^2) P ∧ ∫ a, ‖G k a‖^2 ∂P ≤ B := by
          intro k
          let q : X × Ξ → ℝ := fun p => ‖stochGrad F p.1 p.2‖^2
          have hqm : Measurable q := hA1.measurable_grad.norm.pow_const 2
          have hqi : Integrable q ((P.map (Z k)).prod μ) := by
            rw [integrable_prod_iff hqm.aestronglyMeasurable]
            refine ⟨ae_of_all _ fun z => hg2i z, ?_⟩
            refine Integrable.mono' (integrable_const B)
              (hqm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
              (ae_of_all _ fun z => ?_)
            simp only [q, norm_pow, norm_norm]
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            exact hB z z.2
          have hpm : Measurable (fun a => (Z k a, ω (k+1) a)) := (hZm' k).prodMk (hω.measurable _)
          have hqi' : Integrable q (P.map (fun a => (Z k a, ω (k+1) a))) := by rw [hlaw k]; exact hqi
          refine ⟨hqi'.comp_measurable hpm, ?_⟩
          change ∫ a, q (Z k a, ω (k+1) a) ∂P ≤ B
          rw [← integral_map hpm.aemeasurable hqm.aestronglyMeasurable, hlaw k, integral_prod _ hqi]
          have : IsProbabilityMeasure (P.map (Z k)) := Measure.isProbabilityMeasure_map (hZm' k).aemeasurable
          exact (integral_mono hqi.integral_prod_left (integrable_const B) (fun z => hB z z.2)).trans (by simp)
        let W : ℕ → Ω → ℝ := fun k a =>
          α (k+1) * ∑ r ∈ Finset.Ico (s k) k, α (r+1) * (‖G k a‖^2 + ‖G r a‖^2) +
            α (k+1)^2 * ‖G k a‖^2
        have hWnn : ∀ k a, 0 ≤ W k a := by
          intro k a
          exact add_nonneg (mul_nonneg (hα_pos _).le (Finset.sum_nonneg fun r _ =>
            mul_nonneg (hα_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hWi : ∀ k, Integrable (W k) P := fun k =>
          ((integrable_finset_sum _ (fun r _ => (((hGB k).1.add (hGB r).1).const_mul _))).const_mul _).add
            ((hGB k).1.const_mul _)
        have hWb : ∀ k, ∫ a, W k a ∂P ≤ 2 * B * delaySum α s k + B * α (k+1)^2 := by
          intro k
          have hiS : Integrable (fun a => ∑ r ∈ Finset.Ico (s k) k,
              α (r+1) * (‖G k a‖^2 + ‖G r a‖^2)) P :=
            integrable_finset_sum _ (fun r _ => (((hGB k).1.add (hGB r).1).const_mul _))
          change ∫ a, α (k+1) * (∑ r ∈ Finset.Ico (s k) k,
            α (r+1) * (‖G k a‖^2 + ‖G r a‖^2)) + α (k+1)^2 * ‖G k a‖^2 ∂P ≤ _
          rw [integral_add (hiS.const_mul _) ((hGB k).1.const_mul _), integral_const_mul, integral_const_mul,
            integral_finsetSum (Finset.Ico (s k) k)
              (f := fun r a => α (r+1) * (‖G k a‖^2+‖G r a‖^2))
              (fun r _ => (((hGB k).1.add (hGB r).1).const_mul (α (r+1))))]
          have hS : ∑ r ∈ Finset.Ico (s k) k, ∫ a, α (r+1) * (‖G k a‖^2 + ‖G r a‖^2) ∂P ≤
              2 * B * ∑ r ∈ Finset.Ico (s k) k, α (r+1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            rw [integral_const_mul, integral_add (hGB k).1 (hGB r).1]
            nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hGB k).2 (hGB r).2) (hα_pos (r+1)).le]
          unfold delaySum
          nlinarith [mul_le_mul_of_nonneg_left hS (hα_pos (k+1)).le,
            mul_le_mul_of_nonneg_left (hGB k).2 (sq_nonneg (α (k+1)))]
        have hWsum : ∀ᵐ a ∂P, Summable (fun k => W k a) := by
          have hIsum : Summable (fun k => ∫ a, W k a ∂P) :=
            Summable.of_nonneg_of_le (fun k => integral_nonneg (hWnn k)) hWb
              ((hdel.mul_left (2*B)).add (hsq.mul_left B))
          have hnormsum : Summable (fun k => ∫ a, ‖W k a‖ ∂P) := by
            simpa only [Real.norm_of_nonneg (hWnn _ _)] using hIsum
          have heLp : ∑' k, eLpNorm (W k) 1 P ≠ ⊤ := by
            simp_rw [eLpNorm_one_eq_lintegral_enorm,
              ← ofReal_integral_norm_eq_lintegral_enorm (hWi _)]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hnormsum]
            exact ENNReal.ofReal_ne_top
          filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl (fun k => (hWi k).1) heLp] with a ha
          exact ha.of_norm
        let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => inner ℝ (meanGrad F μ z) (z-xs)
        have hψnn : ∀ z ∈ X, 0 ≤ ψ z := fun z hz => (hVC xs hxs z hz).1
        have hψzero : ∀ z ∈ X, ψ z = 0 → z ∈ solutionSet F μ X :=
          fun z hz => (hVC xs hxs z hz).2
        have hψc : ContinuousOn ψ X := by
          obtain ⟨L, hL⟩ := hA1.lipschitz
          exact hL.continuousOn.inner (continuousOn_id.sub continuousOn_const)
        have hgap : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ X,
            ε ≤ Metric.infDist z (solutionSet F μ X) → δ ≤ ψ z := by
          intro ε hε
          let K := X ∩ {z | ε ≤ Metric.infDist z (solutionSet F μ X)}
          have hK : IsCompact K := hXc.inter_right
            (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine ⟨1, one_pos, fun z hz hzε => ?_⟩
            have hzK : z ∈ K := ⟨hz, hzε⟩
            rw [hKe] at hzK
            exact absurd hzK (Set.notMem_empty z)
          · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKne (hψc.mono Set.inter_subset_left)
            refine ⟨ψ z0, ?_, fun z hz hzε => hmin ⟨hz, hzε⟩⟩
            rcases (hψnn z0 hz0.1).lt_or_eq with h | h
            · exact h
            · have hm := hψzero z0 hz0.1 h.symm
              have he := hz0.2
              simp only [Set.mem_setOf_eq, Metric.infDist_zero_of_mem hm] at he
              linarith
        have hYsum : ∀ n a, Y n a = Y₀ - ∑ r ∈ Finset.range n, α (r+1) • G r a := by
          intro n a
          induction n with
          | zero => simp [hY.1 a]
          | succ n ih =>
            rw [hY.2 n a, Finset.sum_range_succ, ih]
            change Y₀ - (∑ r ∈ Finset.range n, α (r+1) • G r a) - α (n+1) • G n a = _
            abel
        have hYdiff : ∀ n a, ‖proj X (Y n a) - proj X (Y (s n) a)‖ ≤
            ∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖ := by
          intro n a
          refine (hproj_lip _ _).trans ?_
          rw [hYsum n a, hYsum (s n) a, ← Finset.sum_range_add_sum_Ico _ (hA2.2.1 n)]
          have eq : ∀ u v : EuclideanSpace ℝ (Fin d), Y₀ - (u+v) - (Y₀-u) = -v := by intros; abel
          rw [eq, norm_neg]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hα_pos _).le]
        have hErec : ∀ n a, energyAt X xs (Y (n+1) a) ≤ energyAt X xs (Y n a)
            - 2 * (α (n+1) * ψ (Z n a))
            - 2 * (α (n+1) * inner ℝ (e (Z n a, ω (n+1) a)) ((Z n a : EuclideanSpace ℝ (Fin d))-xs))
            + W n a := by
          intro n a
          have hstep := hrec xs n a
          have h1 : inner ℝ (G n a) (proj X (Y n a) - xs) =
              inner ℝ (G n a) ((Z n a : EuclideanSpace ℝ (Fin d))-xs) +
              inner ℝ (G n a) (proj X (Y n a) - (Z n a : EuclideanSpace ℝ (Fin d))) := by
            rw [← inner_add_right]; congr 1; abel
          have h2 : inner ℝ (G n a) ((Z n a : EuclideanSpace ℝ (Fin d))-xs) =
              ψ (Z n a) + inner ℝ (e (Z n a, ω (n+1) a)) ((Z n a : EuclideanSpace ℝ (Fin d))-xs) := by
            dsimp [e, ψ, G]; rw [inner_sub_left]; ring
          have h3 : -inner ℝ (G n a) (proj X (Y n a) - (Z n a : EuclideanSpace ℝ (Fin d))) ≤
              ‖G n a‖ * ∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖ := by
            have hI := abs_real_inner_le_norm (G n a)
              (proj X (Y n a) - (Z n a : EuclideanSpace ℝ (Fin d)))
            have hN := neg_le_abs (inner ℝ (G n a) (proj X (Y n a) - (Z n a : EuclideanSpace ℝ (Fin d))))
            linarith [mul_le_mul_of_nonneg_left (hYdiff n a) (norm_nonneg (G n a))]
          have h4 : 2 * (‖G n a‖ * ∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖) ≤
              ∑ r ∈ Finset.Ico (s n) n, α (r+1) * (‖G n a‖^2 + ‖G r a‖^2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            nlinarith [mul_nonneg (hα_pos (r+1)).le (sq_nonneg (‖G n a‖ - ‖G r a‖))]
          change energyAt X xs (Y (n+1) a) ≤ energyAt X xs (Y n a)
            - 2 * α (n+1) * inner ℝ (G n a) (proj X (Y n a)-xs) + α (n+1)^2 * ‖G n a‖^2 at hstep
          rw [h1, h2] at hstep
          dsimp only [W]
          nlinarith [mul_le_mul_of_nonneg_left h3 (hα_pos (n+1)).le,
            mul_le_mul_of_nonneg_left h4 (hα_pos (n+1)).le]
        obtain ⟨L, hL⟩ := hA1.lipschitz
        let J : ℝ := L * R + (1+B)
        have hJ0 : 0 ≤ J := by dsimp [J]; positivity
        have hψlip : ∀ u ∈ X, ∀ v ∈ X, ψ u ≤ ψ v + J * ‖u-v‖ := by
          intro u hu v hv
          have h1 : ‖meanGrad F μ u-meanGrad F μ v‖ ≤ L * ‖u-v‖ := hL.norm_sub_le hu hv
          have h2 := real_inner_le_norm (meanGrad F μ u-meanGrad F μ v) (u-xs)
          have h3 := real_inner_le_norm (meanGrad F μ v) (u-v)
          have h4 : ‖meanGrad F μ u-meanGrad F μ v‖ * ‖u-xs‖ ≤ (L * ‖u-v‖) * R :=
            mul_le_mul h1 (hR u hu) (norm_nonneg _) (by positivity)
          have h5 : ‖meanGrad F μ v‖ * ‖u-v‖ ≤ (1+B) * ‖u-v‖ :=
            mul_le_mul_of_nonneg_right (hmn ⟨v,hv⟩) (norm_nonneg _)
          have eq : ψ u-ψ v = inner ℝ (meanGrad F μ u-meanGrad F μ v) (u-xs) +
              inner ℝ (meanGrad F μ v) (u-v) := by
            dsimp only [ψ]
            simp only [inner_sub_left, inner_sub_right]
            ring
          dsimp only [J]
          nlinarith
        filter_upwards [hWsum, hNlim, hMlim] with a hWa hNa hMa
        obtain ⟨c, hc⟩ := hNa
        obtain ⟨m, hm⟩ := hMa
        let Aold : ℕ → ℝ := fun n => α (n+1) * ψ (Z n a)
        let N : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n,
          α (k+1) * inner ℝ (e (Z k a, ω (k+1) a)) ((Z k a : EuclideanSpace ℝ (Fin d))-xs)
        have hAoldnn : ∀ n, 0 ≤ Aold n := fun n => mul_nonneg (hα_pos _).le (hψnn _ (Z n a).2)
        have hpart : ∀ n, energyAt X xs (Y n a) + 2 * ∑ k ∈ Finset.range n, Aold k + 2 * N n ≤
            energyAt X xs (Y 0 a) + ∑ k ∈ Finset.range n, W k a := by
          intro n
          induction n with
          | zero => simp [N]
          | succ n ih =>
            have h1 := hErec n a
            simp only [N, Finset.sum_range_succ] at ih ⊢
            dsimp only [Aold] at ih ⊢
            linarith
        have hNb : BddBelow (Set.range N) := hc.bddBelow_range
        obtain ⟨b, hb⟩ := hNb
        have hAoldsum : Summable Aold := by
          refine summable_of_sum_range_le hAoldnn (c := (energyAt X xs (Y 0 a) + ∑' k, W k a - 2*b)/2) ?_
          intro n
          have h1 := hpart n
          have h2 := hWa.sum_le_tsum (Finset.range n) (fun k _ => hWnn k a)
          have h3 := henergy_nonneg xs hxsX (Y n a)
          have h4 : b ≤ N n := hb (Set.mem_range_self n)
          linarith
        let A : ℕ → ℝ := fun n => α (n+1) * ψ (proj X (Y n a))
        have hAnn : ∀ n, 0 ≤ A n := fun n => mul_nonneg (hα_pos _).le (hψnn _ (hproj_spec _).1)
        have hAsum : Summable A := by
          refine Summable.of_nonneg_of_le hAnn (fun n => ?_)
            (hAoldsum.add ((hdel.add hWa).mul_left J))
          have h1 := hψlip (proj X (Y n a)) (hproj_spec _).1 (Z n a) (Z n a).2
          have h2 : ψ (proj X (Y n a)) ≤ ψ (Z n a) + J *
              (∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖) := by
            have hh := mul_le_mul_of_nonneg_left (hYdiff n a) hJ0
            linarith
          have h3 : ∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖ ≤
              (∑ r ∈ Finset.Ico (s n) n, α (r+1)) +
              (∑ r ∈ Finset.Ico (s n) n, α (r+1) * (‖G n a‖^2+‖G r a‖^2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun r _ => ?_
            have hh : ‖G r a‖ ≤ 1 + (‖G n a‖^2+‖G r a‖^2) := by
              nlinarith [sq_nonneg (‖G r a‖-1), sq_nonneg ‖G n a‖]
            nlinarith [mul_le_mul_of_nonneg_left hh (hα_pos (r+1)).le]
          have h4 : α (n+1) * (∑ r ∈ Finset.Ico (s n) n, α (r+1) * ‖G r a‖) ≤
              delaySum α s n + W n a := by
            have hh := mul_le_mul_of_nonneg_left h3 (hα_pos (n+1)).le
            dsimp only [delaySum, W]
            nlinarith [mul_nonneg (sq_nonneg (α (n+1))) (sq_nonneg ‖G n a‖)]
          dsimp only [A, Aold]
          nlinarith [mul_le_mul_of_nonneg_left h2 (hα_pos (n+1)).le,
            mul_le_mul_of_nonneg_left h4 hJ0]
        let z : ℕ → EuclideanSpace ℝ (Fin d) := fun n => Y n a + M n a - m
        let x : ℕ → EuclideanSpace ℝ (Fin d) := fun n => proj X (z n)
        let K : ℝ := 1+B
        have hK0 : 0 ≤ K := by dsimp [K]; linarith
        have hzstep : ∀ n, z (n+1) - z n = -(α (n+1) • meanGrad F μ (Z n a)) := by
          intro n
          have hMs : M (n+1) a = M n a + α (n+1) • e (Z n a, ω (n+1) a) := by
            exact Finset.sum_range_succ _ n
          dsimp only [z]
          rw [hY.2 n a, hMs]
          dsimp only [e]
          rw [smul_sub]
          change (Y n a - α (n+1) • stochGrad F (Z n a) (ω (n+1) a) +
            (M n a + (α (n+1) • stochGrad F (Z n a) (ω (n+1) a) -
              α (n+1) • meanGrad F μ (Z n a))) - m) - (Y n a + M n a - m) = _
          abel
        have hzstepn : ∀ n, ‖z (n+1) - z n‖ ≤ K * α (n+1) := by
          intro n
          rw [hzstep n, norm_neg, norm_smul, Real.norm_of_nonneg (hα_pos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hmn (Z n a)) (hα_pos _).le
        have hzdrift : ∀ i j, i ≤ j → ‖z j-z i‖ ≤ K * ∑ r ∈ Finset.Ico i j, α (r+1) := by
          intro i j hij
          induction j, hij using Nat.le_induction with
          | base => simp
          | succ j hij ih =>
            rw [Finset.sum_Ico_succ_top hij, mul_add]
            calc ‖z (j+1)-z i‖ = ‖(z j-z i)+(z (j+1)-z j)‖ := by congr 1; abel
              _ ≤ ‖z j-z i‖ + ‖z (j+1)-z j‖ := norm_add_le _ _
              _ ≤ _ := add_le_add ih (hzstepn j)
        have hzm : ∀ n, ‖z n-Y n a‖ = ‖M n a-m‖ := by
          intro n; congr 1; dsimp only [z]; abel
        have hM0 : Tendsto (fun n => ‖M n a-m‖) atTop (𝓝 0) := by
          have hh := (hm.sub_const m).norm
          simpa using hh
        have hclose : Tendsto (fun n => ‖x n - proj X (Y n a)‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hM0
          exact (hproj_lip _ _).trans (le_of_eq (hzm n))
        have hxmove : ∀ n, Metric.infDist (x (n+1)) (solutionSet F μ X) ≤
            Metric.infDist (x n) (solutionSet F μ X) + K * α (n+1) := by
          intro n
          have h1 := Metric.infDist_le_infDist_add_dist (s := solutionSet F μ X) (x := x (n+1)) (y := x n)
          rw [dist_eq_norm] at h1
          have h2 : ‖x (n+1)-x n‖ ≤ K * α (n+1) := (hproj_lip _ _).trans (hzstepn n)
          linarith
        have hxlim : Tendsto (fun n => Metric.infDist (x n) (solutionSet F μ X)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨δ, hδpos, hδψ0⟩ := hgap (ε/4) (by linarith)
          obtain ⟨N0, hN0⟩ : ∃ N0, ∀ n ≥ N0, ‖x n-proj X (Y n a)‖ < ε/4 :=
            eventually_atTop.1 (hclose.eventually (gt_mem_nhds (by linarith)))
          have hδψ : ∀ n ≥ N0, ε/2 ≤ Metric.infDist (x n) (solutionSet F μ X) → δ ≤ ψ (proj X (Y n a)) := by
            intro n hn hd
            apply hδψ0 _ (hproj_spec _).1
            have h1 := Metric.infDist_le_infDist_add_dist (s := solutionSet F μ X)
              (x := x n) (y := proj X (Y n a))
            rw [dist_eq_norm] at h1
            linarith [hN0 n hn]
          let K' := K+1
          have hK'pos : 0 < K' := by dsimp [K']; linarith
          let η := δ * ε / (4*K')
          have hη : 0 < η := by positivity
          obtain ⟨N1, hN1⟩ : ∃ N1, ∀ i j, N1 ≤ i → i ≤ j → ∑ k ∈ Finset.Ico i j, A k < η := by
            have ht := hAsum.hasSum.tendsto_sum_nat
            have hev := (tendsto_order.1 ht).1 (∑' n, A n - η) (by linarith)
            obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
            refine ⟨N1, fun i j hi hij => ?_⟩
            rw [Finset.sum_Ico_eq_sub _ hij]
            have h1 := hN1 i hi
            have h2 := hAsum.sum_le_tsum (Finset.range j) (fun k _ => hAnn k)
            linarith
          obtain ⟨N2, hN2⟩ : ∃ N2, ∀ n ≥ N2, K * α (n+1) < ε/4 := by
            have ht := hα0.const_mul K
            rw [mul_zero] at ht
            exact eventually_atTop.1 (ht.eventually (gt_mem_nhds (by linarith)))
          let N3 := max N1 (max N2 N0)
          obtain ⟨i, hi, hid⟩ : ∃ i ≥ N3, Metric.infDist (x i) (solutionSet F μ X) < ε/2 := by
            by_contra hc
            push Not at hc
            apply hdiv
            refine (summable_nat_add_iff N3).mp ?_
            have hsA : Summable (fun n => A (n+N3)/δ) :=
              ((summable_nat_add_iff (f := A) N3).mpr hAsum).div_const δ
            refine Summable.of_nonneg_of_le (fun n => (hα_pos _).le) (fun n => ?_) hsA
            have hn0 : N0 ≤ n+N3 := le_trans (le_trans (le_max_right N2 N0) (le_max_right N1 (max N2 N0))) (Nat.le_add_left _ _)
            have h1 := hδψ (n+N3) hn0 (hc (n+N3) (by omega))
            rw [le_div_iff₀ hδpos]
            change α (n+N3+1) * δ ≤ α (n+N3+1) * ψ (proj X (Y (n+N3) a))
            exact mul_le_mul_of_nonneg_left h1 (hα_pos _).le
          have hi1 : N1 ≤ i := le_trans (le_max_left _ _) hi
          have hi2 : N2 ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
          have hi0 : N0 ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
          have hinv : ∀ j, i ≤ j → Metric.infDist (x j) (solutionSet F μ X) -
              (K'/δ) * ∑ k ∈ Finset.Ico i j, A k < 3*ε/4 := by
            intro j hij
            induction j, hij using Nat.le_induction with
            | base => simp; linarith
            | succ j hij ih =>
              rw [Finset.sum_Ico_succ_top hij]
              have hmv := hxmove j
              have hsumnn : 0 ≤ ∑ k ∈ Finset.Ico i j, A k := Finset.sum_nonneg fun k _ => hAnn k
              by_cases hd : ε/2 ≤ Metric.infDist (x j) (solutionSet F μ X)
              · have h1 := hδψ j (le_trans hi0 hij) hd
                have h2 : K * α (j+1) ≤ (K'/δ) * A j := by
                  have hα := (hα_pos (j+1)).le
                  have heq : (K'/δ) * A j = K' * α (j+1) * (ψ (proj X (Y j a))/δ) := by dsimp only [A]; ring
                  rw [heq]
                  have hψ : 1 ≤ ψ (proj X (Y j a))/δ := (one_le_div hδpos).2 h1
                  have h5 := mul_le_mul_of_nonneg_left hψ (mul_nonneg hK'pos.le hα)
                  have h6 : K * α (j+1) ≤ K' * α (j+1) := by dsimp [K']; nlinarith
                  linarith
                rw [mul_add]; linarith
              · push Not at hd
                have h3 := hN2 j (le_trans hi2 hij)
                have h4 : 0 ≤ (K'/δ) * (∑ k ∈ Finset.Ico i j, A k + A j) :=
                  mul_nonneg (by positivity) (add_nonneg hsumnn (hAnn j))
                linarith
          refine ⟨i, fun j hij => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
          have h1 := hinv j hij
          have h2 := hN1 i j hi1 hij
          have h3 : (K'/δ) * ∑ k ∈ Finset.Ico i j, A k < (K'/δ) * η :=
            mul_lt_mul_of_pos_left h2 (by positivity)
          have h4 : (K'/δ) * η = ε/4 := by dsimp only [η]; field_simp
          linarith
        have hbd : ∀ n, Metric.infDist (proj X (Y n a)) (solutionSet F μ X) ≤
            Metric.infDist (x n) (solutionSet F μ X) + ‖M n a-m‖ := by
          intro n
          have h1 := Metric.infDist_le_infDist_add_dist (s := solutionSet F μ X)
            (x := proj X (Y n a)) (y := x n)
          rw [dist_eq_norm] at h1
          have h2 : ‖proj X (Y n a)-x n‖ ≤ ‖M n a-m‖ := by
            calc _ ≤ ‖Y n a-z n‖ := hproj_lip _ _
              _ = ‖M n a-m‖ := by rw [norm_sub_rev, hzm]
          linarith
        exact squeeze_zero (fun _ => Metric.infDist_nonneg) hbd (by simpa using hxlim.add hM0)
