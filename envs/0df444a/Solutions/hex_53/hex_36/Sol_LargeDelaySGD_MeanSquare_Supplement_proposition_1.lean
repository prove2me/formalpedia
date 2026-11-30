-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:10.418293+00:00
-- url     : https://prove2.me/submissions/4e9037fe-a62a-4cd7-b268-09e3ce60cba6

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X) (hA3 : VariationallyCoherent F μ X)
    (hA4 : Assumption4 X (solutionSet F μ X))
    (α : ℕ → ℝ) (s : ℕ → ℕ) (hA2 : Assumption2 α s)
    (y₀ : EuclideanSpace ℝ (Fin d)) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (hy : IsDAGD F μ X α s y₀ y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Metric.infDist (proj X (y (φ k))) (solutionSet F μ X)) atTop (𝓝 0) := by
        set_option maxHeartbeats 400000 in
          classical
          by_cases hempty : solutionSet F μ X = ∅
          · exact ⟨id, strictMono_id, by simpa [hempty] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩
          obtain ⟨xs, hxs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          have hp (u : EuclideanSpace ℝ (Fin d)) :
              proj X u ∈ X ∧ ∀ z ∈ X, ‖u - proj X u‖ ≤ ‖u - z‖ := by
            obtain ⟨p, hp, heq⟩ := exists_norm_eq_iInf_of_complete_convex hXne hXc.isComplete hXcv u
            have hex : ∃ p ∈ X, ∀ z ∈ X, ‖u - p‖ ≤ ‖u - z‖ := by
              refine ⟨p, hp, fun z hz => ?_⟩
              rw [heq]
              exact ciInf_le (f := fun w : X => ‖u - w‖) ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg (u - (a : EuclideanSpace ℝ (Fin d)))⟩ ⟨z, hz⟩
            simpa only [proj, SolodovSvaiterVI.Alg21.projOnto, dif_pos hex] using Classical.choose_spec hex
          letI : Nonempty X := hXne.to_subtype
          have hpi (u : EuclideanSpace ℝ (Fin d)) (z) (hz : z ∈ X) :
              inner ℝ (u - proj X u) (z - proj X u) ≤ 0 := by
            apply (norm_eq_iInf_iff_real_inner_le_zero hXcv (hp u).1).mp ?_ z hz
            apply le_antisymm
            · exact le_ciInf (fun z : X => (hp u).2 z z.2)
            · exact ciInf_le (f := fun w : X => ‖u - w‖) ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg (u - (a : EuclideanSpace ℝ (Fin d)))⟩ ⟨proj X u, (hp u).1⟩
          have hpLip (u v : EuclideanSpace ℝ (Fin d)) : ‖proj X u - proj X v‖ ≤ ‖u - v‖ := by
            have h1 := hpi u (proj X v) (hp v).1
            have h2 := hpi v (proj X u) (hp u).1
            have h3 := real_inner_le_norm (u - v) (proj X u - proj X v)
            have he : ‖proj X u - proj X v‖ ^ 2 ≤ inner ℝ (u - v) (proj X u - proj X v) := by
              rw [← real_inner_self_eq_norm_sq]
              simp only [inner_sub_left, inner_sub_right] at *
              nlinarith [real_inner_comm (proj X u) (proj X v)]
            nlinarith [norm_nonneg (proj X u - proj X v), norm_nonneg (u - v)]
          have hEpos (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ energyAt X xs u := by
            have hi := hpi u xs hxs.1
            have hn := sq_nonneg ‖proj X u - xs‖
            rw [norm_sub_sq_real] at hn
            unfold energyAt
            simp only [inner_sub_left, inner_sub_right] at hi ⊢
            rw [real_inner_self_eq_norm_sq] at hi
            nlinarith [real_inner_comm (proj X u) xs]
          have hEstep (u v : EuclideanSpace ℝ (Fin d)) :
              energyAt X xs v ≤ energyAt X xs u +
                2 * inner ℝ (v - u) (proj X u - xs) + 2 * ‖v - u‖ ^ 2 := by
            have hi := hpi u (proj X v) (hp v).1
            have hj := real_inner_le_norm (v - u) (proj X v - proj X u)
            have hl := hpLip v u
            have hn := sq_nonneg ‖proj X v - proj X u‖
            have hc : inner ℝ (v - u) (proj X v - proj X u) ≤ ‖v - u‖ ^ 2 := by
              calc
                _ ≤ ‖v - u‖ * ‖proj X v - proj X u‖ := hj
                _ ≤ ‖v - u‖ * ‖v - u‖ := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
                _ = _ := (sq _).symm
            rw [norm_sub_sq_real] at hn
            unfold energyAt
            simp only [inner_sub_left, inner_sub_right] at hi hc ⊢
            rw [real_inner_self_eq_norm_sq] at hi
            nlinarith [real_inner_comm (proj X v) (proj X u)]
          obtain ⟨L, hL⟩ := hA1.lipschitz
          have hgcont : ContinuousOn (meanGrad F μ) X := hL.continuousOn
          obtain ⟨M, hM⟩ := (hXc.image_of_continuousOn hgcont).isBounded.exists_norm_le
          have hMpos : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨xs, hxs.1, rfl⟩)
          have hbound (z) (hz : z ∈ X) : ‖meanGrad F μ z‖ ≤ M := hM _ ⟨z, hz, rfl⟩
          let x := fun n => proj X (y n)
          have hx (n) : x n ∈ X := (hp _).1
          have hg (z) (hz : z ∈ X) :
              0 ≤ inner ℝ (meanGrad F μ z) (z - xs) ∧
                (inner ℝ (meanGrad F μ z) (z - xs) = 0 → z ∈ solutionSet F μ X) := by
            have hint : Integrable (stochGrad F z) μ := (hA1.memLp z hz).integrable (by norm_num)
            have hi : (∫ ξ, inner ℝ (stochGrad F z ξ) (z - xs) ∂μ) =
                inner ℝ (meanGrad F μ z) (z - xs) := by
              calc
                _ = ∫ ξ, inner ℝ (z - xs) (stochGrad F z ξ) ∂μ :=
                  integral_congr_ae (Filter.Eventually.of_forall (fun ξ => real_inner_comm _ _))
                _ = inner ℝ (z - xs) (meanGrad F μ z) := integral_inner hint _
                _ = _ := real_inner_comm _ _
            simpa only [hi] using hA3 xs hxs z hz
          have hgeneral
              (ha0 : Tendsto α atTop (𝓝 0))
              (hadiv : ¬ Summable α)
              (hdel : Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0)) :
              ∃ φ : ℕ → ℕ, StrictMono φ ∧
                Tendsto (fun k => Metric.infDist (x (φ k)) (solutionSet F μ X)) atTop (𝓝 0) := by
            have hmove (a b : ℕ) (hab : a ≤ b) :
                ‖y b - y a‖ ≤ M * ∑ r ∈ Finset.Ico a b, α (r + 1) := by
              have hsum : y b - y a = ∑ r ∈ Finset.Ico a b, (y (r + 1) - y r) := by
                rw [Finset.sum_Ico_sub (fun n => y n) hab]
              rw [hsum, Finset.mul_sum]
              apply (norm_sum_le _ _).trans
              apply Finset.sum_le_sum
              intro r hr
              rw [hy.2 r, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
                abs_of_pos (hA2.1 (r + 1))]
              simpa [mul_comm] using mul_le_mul_of_nonneg_left (hbound _ (hx (s r))) (hA2.1 (r+1)).le
            have hstale : Tendsto (fun n => ‖x n - x (s n)‖) atTop (𝓝 0) := by
              apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (hpLip _ _).trans (hmove _ _ (hA2.2.1 n)))
              simpa using hdel.const_mul M
            let gap := fun z => inner ℝ (meanGrad F μ z) (z - xs)
            have hgapcont : ContinuousOn gap X := hgcont.inner (continuousOn_id.sub continuousOn_const)
            have hrec (n : ℕ) : energyAt X xs (y (n+1)) ≤ energyAt X xs (y n) -
                2 * α (n+1) * gap (x (s n)) + α (n+1) *
                  (2 * M * ‖x n - x (s n)‖ + 2 * α (n+1) * M^2) := by
              have he := hEstep (y n) (y (n+1))
              have hnorm : ‖y (n+1) - y n‖ ≤ α (n+1) * M := by
                rw [hy.2 n, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (hA2.1 _)]
                exact mul_le_mul_of_nonneg_left (hbound _ (hx (s n))) (hA2.1 _).le
              have herr := real_inner_le_norm (meanGrad F μ (x (s n))) (x (s n) - x n)
              have herr' : inner ℝ (meanGrad F μ (x (s n))) (x (s n) - x n) ≤ M * ‖x n - x (s n)‖ := by
                calc
                  _ ≤ ‖meanGrad F μ (x (s n))‖ * ‖x (s n) - x n‖ := herr
                  _ ≤ M * ‖x (s n) - x n‖ := mul_le_mul_of_nonneg_right (hbound _ (hx _)) (norm_nonneg _)
                  _ = _ := by rw [norm_sub_rev]
              have hsq : ‖y (n+1) - y n‖ ^ 2 ≤ (α (n+1) * M)^2 :=
                (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hA2.1 _).le hMpos)).mpr hnorm
              have herrmul := mul_le_mul_of_nonneg_left herr' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hA2.1 (n+1)).le)
              have hid : inner ℝ (meanGrad F μ (x (s n))) (x n - xs) =
                  gap (x (s n)) - inner ℝ (meanGrad F μ (x (s n))) (x (s n) - x n) := by
                dsimp [gap]
                simp only [inner_sub_right]
                ring
              rw [hy.2 n, sub_sub_cancel_left, inner_neg_left, inner_smul_left] at he
              change energyAt X xs (y n - α (n+1) • meanGrad F μ (x (s n))) ≤ _ at he
              rw [← hy.2 n] at he
              change energyAt X xs (y (n+1)) ≤ energyAt X xs (y n) +
                2 * (-(α (n+1) * inner ℝ (meanGrad F μ (x (s n))) (x n - xs))) + _ at he
              rw [hid] at he
              rw [hy.2 n, sub_sub_cancel_left] at hsq
              nlinarith
            have herrlim : Tendsto (fun n => 2 * M * ‖x n - x (s n)‖ + 2 * α (n+1) * M^2)
                atTop (𝓝 0) := by
              have ha1 := ha0.comp (tendsto_add_atTop_nat 1)
              simpa using (hstale.const_mul (2*M)).add ((ha1.const_mul 2).mul_const (M^2))
            have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, gap (x (s n)) < ε := by
              by_contra hf
              have hf' : ∀ᶠ n in atTop, ε ≤ gap (x (s n)) := by
                simpa only [not_frequently, not_lt] using hf
              have he' : ∀ᶠ n in atTop, 2 * M * ‖x n - x (s n)‖ + 2 * α (n+1) * M^2 ≤ ε :=
                (herrlim.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
              obtain ⟨N, hN⟩ := eventually_atTop.mp (hf'.and he')
              have hdec (n) (hn : N ≤ n) : energyAt X xs (y (n+1)) ≤ energyAt X xs (y n) - ε * α (n+1) := by
                have hh := hrec n
                have ha := hA2.1 (n+1)
                have hh1 := mul_le_mul_of_nonneg_left (hN n hn).1 ha.le
                have hh2 := mul_le_mul_of_nonneg_left (hN n hn).2 ha.le
                nlinarith
              have hsum (k : ℕ) : ε * (∑ i ∈ Finset.range k, α (N+i+1)) ≤ energyAt X xs (y N) := by
                have htel (k : ℕ) : energyAt X xs (y (N+k)) ≤ energyAt X xs (y N) -
                    ε * ∑ i ∈ Finset.range k, α (N+i+1) := by
                  induction k with
                  | zero => simp
                  | succ k hk =>
                    have hh := hdec (N+k) (by omega)
                    rw [Finset.sum_range_succ]
                    have heq : N + (k+1) = N+k+1 := by omega
                    rw [heq]
                    linarith
                have hh := hEpos (y (N+k))
                linarith [htel k]
              apply hadiv
              rw [← summable_nat_add_iff (N+1)]
              apply summable_of_sum_range_le (c := energyAt X xs (y N) / ε)
              · intro n; exact (hA2.1 _).le
              · intro n
                apply (le_div_iff₀ hε).mpr
                simpa [mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsum n
            obtain ⟨φ, hφ, hφgap⟩ := extraction_forall_of_frequently (fun n : ℕ =>
              hfreq (1 / ((n : ℝ)+1)) (by positivity))
            have hφlim : Tendsto (fun n => gap (x (s (φ n)))) atTop (𝓝 0) := by
              apply squeeze_zero (fun n => (hg _ (hx _)).1) (fun n => (hφgap n).le)
              exact tendsto_one_div_add_atTop_nhds_zero_nat
            obtain ⟨z, hz, ψ, hψ, hψlim⟩ := hXc.isSeqCompact (fun n => hx (s (φ n)))
            have hgapz : gap z = 0 := by
              have hlimz : Tendsto gap (𝓝[X] z) (𝓝 (gap z)) := hgapcont z hz
              have hlim := hlimz.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψlim
                (Filter.Eventually.of_forall (fun n => hx _)))
              exact tendsto_nhds_unique hlim (hφlim.comp hψ.tendsto_atTop)
            have hzsol : z ∈ solutionSet F μ X := (hg z hz).2 hgapz
            have hnormlim := hstale.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
            have hdiff : Tendsto (fun n => x (φ (ψ n)) - x (s (φ (ψ n)))) atTop (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mpr hnormlim
            have hxlim : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 z) := by
              simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add hψlim
            refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
            have hi := (Metric.continuous_infDist_pt (solutionSet F μ X)).tendsto z |>.comp hxlim
            simpa only [Metric.infDist_zero_of_mem hzsol, Function.comp_def] using hi
          have hcofinal (f : ℕ → ℝ) (hf : ∀ n : ℕ, (n : ℝ) ≤ f (s n)) : Tendsto s atTop atTop := by
            apply tendsto_atTop.2
            intro N
            obtain ⟨C, hC⟩ := ((Finset.range N).finite_toSet.image f).bddAbove
            obtain ⟨K, hK⟩ := exists_nat_gt C
            refine eventually_atTop.2 ⟨K, fun n hn => ?_⟩
            by_contra hsn
            have hsN : s n < N := by omega
            have hh : f (s n) ≤ C := hC ⟨s n, by simpa using hsN, rfl⟩
            have hkn : (K : ℝ) ≤ n := by exact_mod_cast hn
            linarith [hf n]
          have hlogbound : ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) ≤ t →
              1 ≤ t ∧ 1 ≤ Real.log t ∧ 1 ≤ Real.log (Real.log t) := by
            obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
              ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
              ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)))
            obtain ⟨N, hN⟩ := exists_nat_gt T
            exact ⟨N, fun t ht => hT t (by linarith)⟩
          obtain ⟨Nlog, hNlog⟩ := hlogbound
          let slow : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))
          have hslowdiv : ¬ Summable slow := by
            intro hs
            let H : ℝ → ℝ := fun t => Real.log (Real.log (Real.log t))
            let A : ℝ → ℝ := fun t => 1 / (t * Real.log t * Real.log (Real.log t))
            have hder (t : ℝ) (ht : (Nlog : ℝ) ≤ t) : HasDerivAt H (A t) t := by
              obtain ⟨ht1, hl1, hll1⟩ := hNlog t ht
              have ht0 : t ≠ 0 := by linarith
              have hl0 : Real.log t ≠ 0 := by linarith
              have hll0 : Real.log (Real.log t) ≠ 0 := by linarith
              convert (((hasDerivAt_id t).log ht0).log hl0).log hll0 using 1 <;>
                dsimp [H, A] <;> ring
            have hanti : AntitoneOn A (Set.Ici (Nlog : ℝ)) := by
              intro a ha b hb hab
              obtain ⟨ha1, hla, hlla⟩ := hNlog a ha
              obtain ⟨hb1, hlb, hllb⟩ := hNlog b hb
              apply one_div_le_one_div_of_le (by positivity)
              gcongr
            have hinc (n : ℕ) (hn : Nlog ≤ n) : H ((n:ℝ)+1) - H n ≤ A n := by
              have hnn : (Nlog:ℝ) ≤ n := by exact_mod_cast hn
              obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope H A (show (n:ℝ) < (n:ℝ)+1 by linarith)
                (fun t ht => (hder t (by have := ht.1; linarith)).continuousAt.continuousWithinAt)
                (fun t ht => hder t (by have := ht.1; linarith))
              have hh := hanti hnn (by have := ht.1; change (Nlog:ℝ) ≤ t; linarith) ht.1.le
              have he' : A t = H ((n:ℝ)+1) - H n := by simpa using he
              linarith
            have htel (k : ℕ) : H (Nlog+k) ≤ H Nlog + ∑ i ∈ Finset.range k, slow (Nlog+i) := by
              induction k with
              | zero => simp
              | succ k hk =>
                have hh := hinc (Nlog+k) (by omega)
                simp only [Finset.sum_range_succ]
                simp only [Nat.cast_add, Nat.cast_one] at hh ⊢
                dsimp [A] at hh
                dsimp [slow] at hk ⊢
                push_cast at hk ⊢
                simp only [add_assoc] at hh hk ⊢
                linarith
            have hs' : Summable (fun i => slow (Nlog+i)) := by
              simpa [Nat.add_comm] using (summable_nat_add_iff Nlog).mpr hs
            have hpos (i : ℕ) : 0 ≤ slow (Nlog+i) := by
              obtain ⟨h1, h2, h3⟩ := hNlog ((Nlog+i:ℕ):ℝ) (by exact_mod_cast Nat.le_add_right Nlog i)
              dsimp [slow]
              positivity
            have hupper (k : ℕ) : H (Nlog+k) ≤ H Nlog + ∑' i, slow (Nlog+i) := by
              apply (htel k).trans
              exact add_le_add le_rfl (hs'.sum_le_tsum (Finset.range k) (fun i _ => hpos i))
            have hHlim : Tendsto (fun k : ℕ => H (Nlog+k)) atTop atTop := by
              apply (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).comp
              exact tendsto_atTop_add_const_left _ (Nlog:ℝ) tendsto_natCast_atTop_atTop
            obtain ⟨k, -, hk⟩ := exists_lt_of_tendsto_atTop hHlim 0 (H Nlog + ∑' i, slow (Nlog+i))
            exact (not_lt_of_ge (hupper k)) hk
          have hdivcomp (c : ℝ) (hc : 0 < c)
              (hcomp : ∀ᶠ n in atTop, slow n ≤ α n / c) : ¬ Summable α := by
            intro hs
            apply hslowdiv
            apply (hs.div_const c).of_norm_bounded_eventually_nat
            filter_upwards [hcomp, eventually_ge_atTop Nlog] with n hn hN
            have hpos : 0 ≤ slow n := by
              obtain ⟨h1, h2, h3⟩ := hNlog n (by exact_mod_cast hN)
              dsimp [slow]
              positivity
            simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using hn
          have hvanish (c : ℝ) (hupper : ∀ᶠ n in atTop, α n ≤ c / n) : Tendsto α atTop (𝓝 0) := by
            apply squeeze_zero' (Filter.Eventually.of_forall (fun n => (hA2.1 n).le)) hupper
            simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_def] using
              (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul c)
          rcases hA2.2.2 with hreg | hreg | hreg | hreg
          · obtain ⟨⟨D, hD⟩, hsq, hdiv⟩ := hreg
            have ha0 : Tendsto α atTop (𝓝 0) := by
              have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq.tendsto_atTop_zero
              simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_pos (hA2.1 _), Real.sqrt_zero] using hh
            apply hgeneral ha0 hdiv
            have hsinf : Tendsto s atTop atTop := by
              apply tendsto_atTop.2
              intro N
              exact eventually_atTop.2 ⟨N+D, fun n hn => by have := hD n; omega⟩
            apply Metric.tendsto_atTop.2
            intro ε hε
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha0 (ε / ((D:ℝ)+1)) (by positivity)
            obtain ⟨K, hK⟩ := eventually_atTop.mp (hsinf.eventually_ge_atTop N)
            refine ⟨K, fun n hn => ?_⟩
            have hnonneg : 0 ≤ ∑ r ∈ Finset.Ico (s n) n, α (r+1) := Finset.sum_nonneg (fun i _ => (hA2.1 _).le)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
            calc
              _ ≤ ∑ r ∈ Finset.Ico (s n) n, ε / ((D:ℝ)+1) := by
                apply Finset.sum_le_sum
                intro r hr
                have hr' := (Finset.mem_Ico.mp hr).1
                have hh := hN (r+1) (by have := hK n hn; omega)
                rw [Real.dist_eq, sub_zero, abs_of_pos (hA2.1 _)] at hh
                exact hh.le
              _ = (n - s n : ℕ) * (ε / ((D:ℝ)+1)) := by simp
              _ ≤ (D:ℝ) * (ε / ((D:ℝ)+1)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact_mod_cast (show n - s n ≤ D by have := hD n; omega)
              _ < ε := by
                have hd : (0:ℝ) < (D:ℝ)+1 := by positivity
                have heq := div_mul_cancel₀ ε (ne_of_gt hd)
                nlinarith [div_pos hε hd]
          · obtain ⟨p, hp0, hp1, ⟨K, hK⟩, c, hc, N, hα⟩ := hreg
            have hsinf := hcofinal (fun m => (m:ℝ) + K * ((m:ℝ)+1)^p) hK
            have hupper : ∀ᶠ n in atTop, α n ≤ c / n := by
              filter_upwards [eventually_ge_atTop N] with n hn
              exact (hα n hn).le
            have hdiv : ¬ Summable α := by
              apply hdivcomp c hc
              filter_upwards [eventually_ge_atTop N, eventually_ge_atTop Nlog] with n hn hnl
              obtain ⟨h1, h2, h3⟩ := hNlog n (by exact_mod_cast hnl)
              rw [hα n hn, div_right_comm, div_self hc.ne']
              dsimp [slow]
              apply one_div_le_one_div_of_le (by linarith : (0:ℝ) < n)
              calc
                (n:ℝ) = (n:ℝ) * 1 * 1 := by ring
                _ ≤ (n:ℝ) * Real.log n * Real.log (Real.log n) := by gcongr
            apply hgeneral (hvanish c hupper) hdiv
            have hsreal : Tendsto (fun n => (s n : ℝ)+1) atTop atTop :=
              tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hsinf)
            have hlim : Tendsto (fun n => c * K * ((s n:ℝ)+1)^p / ((s n:ℝ)+1)) atTop (𝓝 0) := by
              have hh := (tendsto_rpow_neg_atTop (show 0 < 1-p by linarith)).comp hsreal
              have heq (n : ℕ) : ((s n:ℝ)+1)^p / ((s n:ℝ)+1) = ((s n:ℝ)+1)^(-(1-p)) := by
                rw [← Real.rpow_sub_one (by positivity : ((s n:ℝ)+1) ≠ 0)]
                congr 1
                ring
              simpa only [Function.comp_def, mul_zero, ← heq, mul_div_assoc] using hh.const_mul (c*K)
            apply squeeze_zero' (Filter.Eventually.of_forall (fun n => Finset.sum_nonneg (fun r _ => (hA2.1 _).le))) _ hlim
            filter_upwards [hsinf.eventually_ge_atTop N] with n hn
            have hspos : (0:ℝ) < (s n:ℝ)+1 := by positivity
            have hsum : (∑ r ∈ Finset.Ico (s n) n, α (r+1)) ≤ (n-s n:ℕ) * (c / ((s n:ℝ)+1)) := by
              calc
                _ ≤ ∑ r ∈ Finset.Ico (s n) n, c / ((s n:ℝ)+1) := by
                  apply Finset.sum_le_sum
                  intro r hr
                  have hr' := (Finset.mem_Ico.mp hr).1
                  rw [hα (r+1) (by omega)]
                  apply div_le_div_of_nonneg_left hc.le hspos
                  exact_mod_cast (show s n+1 ≤ r+1 by omega)
                _ = _ := by simp
            have hk : ((n-s n:ℕ):ℝ) ≤ K * ((s n:ℝ)+1)^p := by
              rw [Nat.cast_sub (hA2.2.1 n)]
              linarith [hK n]
            calc
              _ ≤ ((n-s n:ℕ):ℝ) * (c / ((s n:ℝ)+1)) := hsum
              _ ≤ (K * ((s n:ℝ)+1)^p) * (c / ((s n:ℝ)+1)) :=
                mul_le_mul_of_nonneg_right hk (div_nonneg hc.le hspos.le)
              _ = _ := by ring
          · obtain ⟨⟨K, hK⟩, c, hc, N, hα⟩ := hreg
            have hsinf := hcofinal (fun m => (m:ℝ) + K * ((m:ℝ)+1)) hK
            have hupper : ∀ᶠ n in atTop, α n ≤ c / n := by
              filter_upwards [eventually_ge_atTop N, eventually_ge_atTop Nlog] with n hn hnl
              obtain ⟨h1, h2, h3⟩ := hNlog n (by exact_mod_cast hnl)
              rw [hα n hn]
              apply div_le_div_of_nonneg_left hc.le (by linarith : (0:ℝ) < n)
              nlinarith
            have hdiv : ¬ Summable α := by
              apply hdivcomp c hc
              filter_upwards [eventually_ge_atTop N, eventually_ge_atTop Nlog] with n hn hnl
              obtain ⟨h1, h2, h3⟩ := hNlog n (by exact_mod_cast hnl)
              rw [hα n hn, div_right_comm, div_self hc.ne']
              dsimp [slow]
              apply one_div_le_one_div_of_le (by positivity)
              calc
                (n:ℝ) * Real.log n = (n:ℝ) * Real.log n * 1 := by ring
                _ ≤ (n:ℝ) * Real.log n * Real.log (Real.log n) := by gcongr
            apply hgeneral (hvanish c hupper) hdiv
            have hsreal : Tendsto (fun n => (s n:ℝ)+1) atTop atTop :=
              tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hsinf)
            have hlim : Tendsto (fun n => c*K / Real.log ((s n:ℝ)+1)) atTop (𝓝 0) := by
              simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_def] using
                (Real.tendsto_log_atTop.comp hsreal).inv_tendsto_atTop.const_mul (c*K)
            apply squeeze_zero' (Filter.Eventually.of_forall (fun n => Finset.sum_nonneg (fun r _ => (hA2.1 _).le))) _ hlim
            filter_upwards [hsinf.eventually_ge_atTop N, hsinf.eventually_ge_atTop Nlog] with n hn hnl
            have hb := hNlog ((s n:ℝ)+1) (by exact_mod_cast (show Nlog ≤ s n + 1 by omega))
            have hspos : (0:ℝ) < (s n:ℝ)+1 := by positivity
            have hlpos : 0 < Real.log ((s n:ℝ)+1) := by linarith [hb.2.1]
            have hsum : (∑ r ∈ Finset.Ico (s n) n, α (r+1)) ≤
                (n-s n:ℕ) * (c / (((s n:ℝ)+1) * Real.log ((s n:ℝ)+1))) := by
              calc
                _ ≤ ∑ r ∈ Finset.Ico (s n) n, c / (((s n:ℝ)+1) * Real.log ((s n:ℝ)+1)) := by
                  apply Finset.sum_le_sum
                  intro r hr
                  have hr' := (Finset.mem_Ico.mp hr).1
                  have hrle : (s n:ℝ)+1 ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show s n+1 ≤ r+1 by omega)
                  rw [hα (r+1) (by omega)]
                  apply div_le_div_of_nonneg_left hc.le (mul_pos hspos hlpos)
                  gcongr
                _ = _ := by simp
            have hk : ((n-s n:ℕ):ℝ) ≤ K * ((s n:ℝ)+1) := by
              rw [Nat.cast_sub (hA2.2.1 n)]
              linarith [hK n]
            calc
              _ ≤ ((n-s n:ℕ):ℝ) * (c / (((s n:ℝ)+1) * Real.log ((s n:ℝ)+1))) := hsum
              _ ≤ (K * ((s n:ℝ)+1)) * (c / (((s n:ℝ)+1) * Real.log ((s n:ℝ)+1))) :=
                mul_le_mul_of_nonneg_right hk (div_nonneg hc.le (mul_pos hspos hlpos).le)
              _ = _ := by field_simp <;> ring
          · obtain ⟨q, hq, ⟨K, hK⟩, c, hc, N, hα⟩ := hreg
            have hsinf := hcofinal (fun m => (m:ℝ) + K * ((m:ℝ)+1)^q) hK
            have hupper : ∀ᶠ n in atTop, α n ≤ c / n := by
              filter_upwards [eventually_ge_atTop N, eventually_ge_atTop Nlog] with n hn hnl
              obtain ⟨h1, h2, h3⟩ := hNlog n (by exact_mod_cast hnl)
              rw [hα n hn]
              apply div_le_div_of_nonneg_left hc.le (by linarith : (0:ℝ) < n)
              calc
                (n:ℝ) = (n:ℝ) * 1 * 1 := by ring
                _ ≤ (n:ℝ) * Real.log n * Real.log (Real.log n) := by gcongr
            have hdiv : ¬ Summable α := by
              apply hdivcomp c hc
              filter_upwards [eventually_ge_atTop N] with n hn
              rw [hα n hn, div_right_comm, div_self hc.ne']
            apply hgeneral (hvanish c hupper) hdiv
            let C : ℝ := 1 + |K|
            have hC : 1 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (abs_nonneg K)
            have hCpos : 0 < C := by linarith
            have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
            let D : ℝ := 1 + Real.log C + 2*q
            have hpoly (n : ℕ) : (n:ℝ) ≤ C * ((s n:ℝ)+1)^q := by
              have hp := Real.self_le_rpow_of_one_le (show 1 ≤ (s n:ℝ)+1 by have := Nat.cast_nonneg (α := ℝ) (s n); linarith) hq
              have hpow : 0 ≤ ((s n:ℝ)+1)^q := Real.rpow_nonneg (by positivity) _
              calc
                (n:ℝ) ≤ (s n:ℝ) + K * ((s n:ℝ)+1)^q := hK n
                _ ≤ ((s n:ℝ)+1)^q + |K| * ((s n:ℝ)+1)^q :=
                  add_le_add (by linarith) (mul_le_mul_of_nonneg_right (le_abs_self K) hpow)
                _ = _ := by dsimp [C]; ring
            have hsreal : Tendsto (fun n => (s n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hsinf
            have hlim : Tendsto (fun n => c*D / Real.log (Real.log (s n:ℝ))) atTop (𝓝 0) := by
              simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_def] using
                (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hsreal)).inv_tendsto_atTop.const_mul (c*D)
            apply squeeze_zero' (Filter.Eventually.of_forall (fun n => Finset.sum_nonneg (fun r _ => (hA2.1 _).le))) _ hlim
            filter_upwards [hsinf.eventually_ge_atTop N, hsinf.eventually_ge_atTop Nlog,
              hsinf.eventually_ge_atTop 2] with n hn hnl hs2
            obtain ⟨hs1, hls1, hlls1⟩ := hNlog (s n) (by exact_mod_cast hnl)
            have hspos : (0:ℝ) < s n := by linarith
            have hlspos : 0 < Real.log (s n:ℝ) := by linarith
            have hllspos : 0 < Real.log (Real.log (s n:ℝ)) := by linarith
            have hnpos : (0:ℝ) < n := hspos.trans_le (by exact_mod_cast hA2.2.1 n)
            have hlogn : Real.log (n:ℝ) ≤ Real.log C + q * Real.log ((s n:ℝ)+1) := by
              have hh := Real.log_le_log hnpos (hpoly n)
              rwa [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos (by positivity) q).ne',
                Real.log_rpow (by positivity)] at hh
            have hlogs : Real.log ((s n:ℝ)+1) ≤ 2 * Real.log (s n:ℝ) := by
              have hs2' : (2:ℝ) ≤ s n := by exact_mod_cast hs2
              have hh := Real.log_le_log (show (0:ℝ) < (s n:ℝ)+1 by positivity)
                (show (s n:ℝ)+1 ≤ (s n:ℝ)^2 by nlinarith)
              simpa only [Real.log_pow, Nat.cast_ofNat] using hh
            have hbig : 1 + Real.log (n:ℝ) ≤ D * Real.log (s n:ℝ) := by
              have hh := mul_le_mul_of_nonneg_left hlogs (show 0 ≤ q by linarith)
              have hh' := mul_le_mul_of_nonneg_left hls1 (show 0 ≤ 1 + Real.log C by linarith)
              dsimp [D]
              nlinarith
            have hharm : (∑ r ∈ Finset.Ico (s n) n, 1 / ((r+1:ℕ):ℝ)) ≤ 1 + Real.log (n:ℝ) := by
              calc
                _ ≤ ∑ r ∈ Finset.range n, 1 / ((r+1:ℕ):ℝ) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro r hr; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
                  · intro r _ _; positivity
                _ = (harmonic n : ℝ) := by simp [harmonic, one_div]
                _ ≤ _ := harmonic_le_one_add_log n
            have hcoef : 0 ≤ c / (Real.log (s n:ℝ) * Real.log (Real.log (s n:ℝ))) := by positivity
            calc
              _ ≤ ∑ r ∈ Finset.Ico (s n) n,
                  (c / (Real.log (s n:ℝ) * Real.log (Real.log (s n:ℝ)))) * (1 / ((r+1:ℕ):ℝ)) := by
                apply Finset.sum_le_sum
                intro r hr
                have hr' := (Finset.mem_Ico.mp hr).1
                have hrle : (s n:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show s n ≤ r+1 by omega)
                have hrpos : (0:ℝ) < ((r+1:ℕ):ℝ) := by positivity
                have hlu : Real.log (s n:ℝ) ≤ Real.log ((r+1:ℕ):ℝ) := Real.log_le_log hspos hrle
                have hllu : Real.log (Real.log (s n:ℝ)) ≤ Real.log (Real.log ((r+1:ℕ):ℝ)) :=
                  Real.log_le_log hlspos hlu
                rw [hα (r+1) (by omega)]
                calc
                  _ ≤ c / (((r+1:ℕ):ℝ) * Real.log (s n:ℝ) * Real.log (Real.log (s n:ℝ))) := by
                    apply div_le_div_of_nonneg_left hc.le (by positivity)
                    gcongr
                  _ = _ := by ring
              _ = (c / (Real.log (s n:ℝ) * Real.log (Real.log (s n:ℝ)))) *
                  (∑ r ∈ Finset.Ico (s n) n, 1 / ((r+1:ℕ):ℝ)) := (Finset.mul_sum ..).symm
              _ ≤ (c / (Real.log (s n:ℝ) * Real.log (Real.log (s n:ℝ)))) *
                  (D * Real.log (s n:ℝ)) := mul_le_mul_of_nonneg_left (hharm.trans hbig) hcoef
              _ = _ := by field_simp <;> ring
