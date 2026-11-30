-- Prove2me | solution 1 for PrescAnalytics.ERM.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:54:12.473083+00:00
-- url     : https://prove2.me/submissions/fe99a2b0-6c3f-4f5b-9765-a8704ac78712

import Mathlib
import Definitions.hex_c6.hex_55.Def_PrescAnalytics_ERM_Supplement_Prescription
import Definitions.hex_b2.hex_f7.Def_PrescAnalytics_ERM_Supplement_Mixing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics
open PrescAnalytics.ERM
open PrescAnalytics.ERM.Supplement
set_option maxHeartbeats 0

/-- Theorem 6, arXiv:1402.5481v4; both alternatives of Assumption 5 retained. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy dz : ℕ} (hdx : 0 < dx)
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, P.map (S i) = μ)
    (c : EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Z : Set (EuclideanSpace ℝ (Fin dz)))
    (Xs : Set (EuclideanSpace ℝ (Fin dx))) (Ys : Set (EuclideanSpace ℝ (Fin dy)))
    (hXs : ∀ᵐ p ∂μ, p.1 ∈ Xs) (hYs : ∀ᵐ p ∂μ, p.2 ∈ Ys)
    (h3 : PrescAnalytics.KNN.Assumption3 μ c Z)
    (h4 : PrescAnalytics.KNN.Assumption4 c Z Ys)
    (h5 : PrescAnalytics.KNN.Assumption5 μ c Z Xs Ys)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (K : KernelKind) (hmoment : (∀ z ∈ Z, Integrable
      (fun p => |c z p.2| * max (Real.log |c z p.2|) 0) μ))
    (hindep : iIndepFun S P)
    (hbandwidth : δ < 1 / (dx : ℝ)) :
    OptimalAndConsistent P μ c Z (prescription (.kernel K) C δ c Z S) := by
      classical
      obtain ⟨bn, hZne, eh⟩ := h5
      have ac : ∀ u : EuclideanSpace ℝ (Fin dx), 0 ≤ kernel K u := by
        intro u
        unfold kernel
        split_ifs with hu
        · have h0 : 0 ≤ ‖u‖ := norm_nonneg u
          cases K with
          | naive => norm_num
          | epanechnikov =>
            show 0 ≤ 1 - ‖u‖ ^ 2
            nlinarith
          | tricubic =>
            show 0 ≤ (1 - ‖u‖ ^ 3) ^ 3
            have : ‖u‖ ^ 3 ≤ 1 := pow_le_one₀ h0 hu
            positivity
        · exact le_refl 0
      have aj : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N i,
          0 ≤ kernelWeight K C δ xs x N i := by
        intro xs x N i
        unfold kernelWeight
        split_ifs
        · apply div_nonneg (ac _)
          exact Finset.sum_nonneg (fun j _ => ac _)
        · exact le_refl 0
      have an : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N,
          ∑ i ∈ Finset.range N, kernelWeight K C δ xs x N i ≤ 1 := by
        intro xs x N
        have : ∑ i ∈ Finset.range N, kernelWeight K C δ xs x N i
            = (∑ i ∈ Finset.range N, kernelScore K C δ xs x N i) /
              (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          simp [kernelWeight, Finset.mem_range.mp hi]
        rw [this]
        exact div_self_le_one _
      have ba : ∀ᵐ ω ∂P, ∀ i, (S i ω).2 ∈ Ys ∧ (S i ω).1 ∈ Xs := by
        rw [ae_all_iff]
        intro i
        have hY' : ∀ᵐ p ∂(P.map (S i)), p.2 ∈ Ys ∧ p.1 ∈ Xs := by
          rw [hS_law i]; filter_upwards [hYs, hXs] with p h1 h2 using ⟨h1, h2⟩
        exact ae_of_ae_map (hS_meas i).aemeasurable hY'
      have av : ∀ h : EuclideanSpace ℝ (Fin dy) → ℝ,
          Integrable (fun p => h p.2) μ →
          Integrable (fun p => |h p.2| * max (Real.log |h p.2|) 0) μ →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => KNN.weightedMean
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
              atTop (𝓝 (∫ y, h y ∂(μ.condKernel x))) := by
        clear ac aj an ba bn hZne eh
          h3 h4 hXs hYs hmoment c Z Xs Ys
        have co : ∀ u : ℝ, Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
          intro u
          have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
          have heq : (((Real.exp u - (1 + u)) : ℝ) : ℂ) =
              Complex.exp (u : ℂ) - ∑ m ∈ Finset.range 2, (u : ℂ) ^ m / m.factorial := by
            push_cast
            norm_num [Finset.sum_range_succ]
          rw [← heq, Complex.norm_real] at hh
          have hh' : |Real.exp u - (1 + u)| ≤ |u| ^ 2 * Real.exp |u| := by
            simpa only [Complex.norm_real, Real.norm_eq_abs] using hh
          have hh'' := (le_abs_self (Real.exp u - (1 + u))).trans hh'
          rw [sq_abs] at hh''
          linarith
        have cn : ∀ (f : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ),
            Measurable f → ∀ B : ℝ, 0 < B → (∀ p, |f p| ≤ B) →
            ∀ (N : ℕ) (t a : ℝ),
            P {ω | a ≤ t * (∑ i ∈ Finset.range N, f (S i ω) - N * ∫ p, f p ∂μ)} ≤
              ENNReal.ofReal (Real.exp (-a + N * t ^ 2 * Real.exp (|t| * B) *
                ∫ p, (f p) ^ 2 ∂μ)) := by
          intro f hf B hB hfB N t a
          have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B
            (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hfB p)
          have hf2i : Integrable (fun p => (f p) ^ 2) μ :=
            Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B ^ 2)
              (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (hfB p) 2)
          have gl : Integrable (fun p => Real.exp (t * f p)) μ :=
            Integrable.of_bound (by fun_prop) (Real.exp (|t| * B))
              (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                apply Real.exp_le_exp.mpr
                exact (le_abs_self _).trans (by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (hfB p) (abs_nonneg _)))
          have ed : (∫ p, Real.exp (t * f p) ∂μ) ≤
              Real.exp (t * ∫ p, f p ∂μ + t ^ 2 * Real.exp (|t| * B) * ∫ p, (f p) ^ 2 ∂μ) := by
            calc
              _ ≤ ∫ p, (1 + t * f p + (t ^ 2 * Real.exp (|t| * B)) * (f p) ^ 2) ∂μ := by
                apply integral_mono gl
                  (((integrable_const 1).add (hfi.const_mul t)).add
                    (hf2i.const_mul (t ^ 2 * Real.exp (|t| * B))))
                intro p
                refine (co (t * f p)).trans ?_
                have hb : |t * f p| ≤ |t| * B := by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (hfB p) (abs_nonneg _)
                have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
                  (sq_nonneg (t * f p))
                rw [mul_pow] at hh
                simp only [Pi.add_apply] at *
                nlinarith only [hh]
              _ = 1 + t * ∫ p, f p ∂μ + (t ^ 2 * Real.exp (|t| * B)) * ∫ p, (f p) ^ 2 ∂μ := by
                have hj : Integrable (fun p => 1 + t * f p) μ :=
                  (integrable_const 1).add (hfi.const_mul t)
                rw [integral_add hj
                    (hf2i.const_mul _), integral_add (integrable_const 1) (hfi.const_mul t),
                  integral_const_mul, integral_const_mul]
                simp
              _ ≤ _ := by
                linarith only [Real.add_one_le_exp
                  (t * ∫ p, f p ∂μ + t ^ 2 * Real.exp (|t| * B) * ∫ p, (f p) ^ 2 ∂μ)]
          have hi : iIndepFun (fun i ω => f (S i ω)) P := hindep.comp (fun _ => f) (fun _ => hf)
          have hm : ∀ i, Measurable (fun ω => f (S i ω)) := fun i => hf.comp (hS_meas i)
          let X : Ω → ℝ := ∑ i ∈ Finset.range N, fun ω => f (S i ω)
          have hXm : Measurable X := by
            have heq : X = fun ω => ∑ i ∈ Finset.range N, f (S i ω) := by
              funext ω
              simp [X]
            rw [heq]
            exact Finset.measurable_sum _ (fun i _ => hm i)
          have hXb : ∀ ω, |X ω| ≤ N * B := by
            intro ω
            dsimp [X]
            rw [Finset.sum_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc
              _ ≤ ∑ i ∈ Finset.range N, B := Finset.sum_le_sum fun i _ => hfB (S i ω)
              _ = N * B := by simp
          have hmgf : mgf X P t ≤
              Real.exp (N * (t * ∫ p, f p ∂μ + t ^ 2 * Real.exp (|t| * B) * ∫ p, (f p) ^ 2 ∂μ)) := by
            rw [hi.mgf_sum hm]
            have hmgi : ∀ i ∈ Finset.range N, mgf (fun ω => f (S i ω)) P t ≤
                Real.exp (t * ∫ p, f p ∂μ + t ^ 2 * Real.exp (|t| * B) * ∫ p, (f p) ^ 2 ∂μ) := by
              intro i _
              refine le_trans (le_of_eq ?_) ed
              rw [mgf, ← hS_law i, integral_map (hS_meas i).aemeasurable]
              fun_prop
            refine (Finset.prod_le_prod (fun i _ => mgf_nonneg) hmgi).trans_eq ?_
            rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
          have hint : Integrable (fun ω => Real.exp (1 * (t * X ω))) P := by
            refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * (N * B)))
              (ae_of_all _ fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
            apply Real.exp_le_exp.mpr
            exact (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg _))
          have hh := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => t * X ω)
            (t := 1) (a + t * (N * ∫ p, f p ∂μ)) zero_le_one hint
          have he : mgf (fun ω => t * X ω) P 1 = mgf X P t := by simp [mgf]
          rw [he] at hh
          have hb : P.real {ω | a + t * (N * ∫ p, f p ∂μ) ≤ t * X ω} ≤
              Real.exp (-a + N * t ^ 2 * Real.exp (|t| * B) * ∫ p, (f p) ^ 2 ∂μ) := by
            refine hh.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_)
            rw [← Real.exp_add]
            congr 1
            ring
          have hset : {ω | a ≤ t * (∑ i ∈ Finset.range N, f (S i ω) - N * ∫ p, f p ∂μ)} =
              {ω | a + t * (N * ∫ p, f p ∂μ) ≤ t * X ω} := by
            ext ω
            simp only [Set.mem_setOf_eq, X, Finset.sum_apply]
            constructor <;> intro h <;> linarith
          rw [hset, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hb
        have bi : ∀ (f : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (m : ℕ → ℕ) (v : ℕ → ℝ) (A ε : ℝ),
            (∀ k, Measurable (f k)) → (∀ k, 0 < m k) → (∀ k, 0 < v k) → 0 ≤ A → 0 < ε →
            (∀ k p, |f k p| ≤ ε * (m k * v k) / 8) →
            (∀ᶠ k in atTop, ∫ p, (f k p) ^ 2 ∂μ ≤ A * (m k * (v k) ^ 2) / ((k : ℝ) + 1)) →
            ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
              |(∑ i ∈ Finset.range (m k), f k (S i ω)) - m k * ∫ p, f k p ∂μ| <
                ε * (m k * v k) := by
          intro f m v A ε hf hm hv hA hε hfB hvar
          let u : ℕ → ℝ := fun k => Real.sqrt ((k : ℝ) + 1)
          let b : ℕ → ℝ := fun k => ε * (m k * v k) / 8
          let l : ℕ → ℝ := fun k => Real.log (u k) / b k
          have hu : ∀ k, 0 < u k := fun k => Real.sqrt_pos.mpr (by positivity)
          have hu1 : ∀ k, 1 ≤ u k := by
            intro k
            change 1 ≤ Real.sqrt ((k : ℝ) + 1)
            apply Real.le_sqrt_of_sq_le
            nlinarith only [Nat.cast_nonneg (α := ℝ) k]
          have hu2 : ∀ k, (u k) ^ 2 = (k : ℝ) + 1 :=
            fun k => Real.sq_sqrt (by positivity)
          have hb : ∀ k, 0 < b k := by
            intro k
            dsimp [b]
            have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
            exact div_pos (mul_pos hε (mul_pos hmk (hv k))) (by norm_num)
          have hl : ∀ k, 0 ≤ l k := by
            intro k
            exact div_nonneg (Real.log_nonneg (hu1 k)) (hb k).le
          have es : Tendsto u atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
          have herr : Tendsto (fun k => (64 * A / ε ^ 2) * (Real.log (u k) ^ 2 / u k)) atTop (𝓝 0) := by
            have hh : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
              Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
            simpa only [mul_zero, Function.comp_apply] using (hh.comp es).const_mul (64 * A / ε ^ 2)
          have fa : ∀ᶠ k in atTop,
              (64 * A / ε ^ 2) * (Real.log (u k) ^ 2 / u k) ≤ 1 ∧
                1 ≤ 2 * Real.log (u k) ∧ 0 < l k := by
            have hlog := Real.tendsto_log_atTop.comp es
            filter_upwards [herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
              hlog.eventually (eventually_ge_atTop (1 : ℝ))] with k hk hk'
            change 1 ≤ Real.log (u k) at hk'
            refine ⟨hk.le, by linarith, div_pos (by linarith) (hb k)⟩
          have az : ∀ σ : ℝ, |σ| = 1 →
              ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
                σ * ((∑ i ∈ Finset.range (m k), f k (S i ω)) - m k * ∫ p, f k p ∂μ) <
                  ε * (m k * v k) := by
            intro σ hσ
            obtain ⟨k0, hk0⟩ := eventually_atTop.mp (fa.and hvar)
            let E : ℕ → Set Ω := fun k => if k0 ≤ k then
              {ω | l k * (ε * (m k * v k)) ≤ (l k * σ) *
                ((∑ i ∈ Finset.range (m k), f k (S i ω)) - m k * ∫ p, f k p ∂μ)} else ∅
            have ag : ∀ k, P (E k) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 3) := by
              intro k
              by_cases hk : k0 ≤ k
              swap
              · simp [E, if_neg hk]
              have hkL := (hk0 k hk).1
              have he1 : |l k * σ| * b k = Real.log (u k) := by
                rw [abs_mul, abs_of_nonneg (hl k), hσ, mul_one]
                exact div_mul_cancel₀ _ (hb k).ne'
              have he2 : (l k * σ) ^ 2 = (l k) ^ 2 := by
                have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
                rw [mul_pow, hσ2, mul_one]
              have gg : (m k : ℝ) * (l k * σ) ^ 2 * Real.exp (|l k * σ| * b k) *
                  (∫ p, (f k p) ^ 2 ∂μ) ≤
                    (64 * A / ε ^ 2) * (Real.log (u k) ^ 2 / u k) := by
                rw [he1, he2, Real.exp_log (hu k)]
                refine (mul_le_mul_of_nonneg_left ((hk0 k hk).2) (by positivity)).trans_eq ?_
                rw [← hu2 k]
                dsimp only [l, b]
                have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
                field_simp [(hb k).ne', hm0, (hv k).ne', hε.ne', (hu k).ne']
                <;> ring
              have ha : l k * (ε * (m k * v k)) = 8 * Real.log (u k) := by
                dsimp only [l, b]
                have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
                field_simp [hm0, (hv k).ne', hε.ne']
                <;> ring
              have hh := cn (f k) (hf k) (b k) (hb k) (hfB k) (m k) (l k * σ)
                (l k * (ε * (m k * v k)))
              simp only [E, if_pos hk]
              refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
              calc
                _ ≤ Real.exp (-6 * Real.log (u k)) := by
                  apply Real.exp_le_exp.mpr
                  rw [ha]
                  linarith only [gg, hkL.1, hkL.2.1]
                _ = 1 / ((k : ℝ) + 1) ^ 3 := by
                  rw [show -6 * Real.log (u k) = -((6 : ℕ) * Real.log (u k)) by norm_num,
                    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (hu k)]
                  have hh : (u k) ^ 6 = ((k : ℝ) + 1) ^ 3 := by
                    rw [← hu2 k]
                    ring
                  rw [hh, one_div]
            have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
              have hh : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 3) := by
                exact Real.summable_one_div_nat_pow.mpr (by norm_num)
              simpa only [Nat.cast_add, Nat.cast_one] using
                (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 3) 1).mpr hh
            have hfin : (∑' k, P (E k)) ≠ ∞ := by
              apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum ag)
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
              exact ENNReal.ofReal_ne_top
            filter_upwards [ae_eventually_notMem hfin] with ω hω
            filter_upwards [hω, eventually_ge_atTop k0] with k hk hk'
            simp only [E, if_pos hk', Set.mem_setOf_eq, not_le] at hk
            have hh : l k * (σ * ((∑ i ∈ Finset.range (m k), f k (S i ω)) -
                m k * ∫ p, f k p ∂μ)) < l k * (ε * (m k * v k)) := by linarith only [hk]
            exact lt_of_mul_lt_mul_left hh (hl k)
          filter_upwards [az 1 (by norm_num), az (-1) (by norm_num)] with ω hωp hωn
          filter_upwards [hωp, hωn] with k hp hn
          rw [abs_lt]
          constructor <;> linarith only [hp, hn]
        have ib : ∀ (w : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (m : ℕ → ℕ) (q : ℕ → ℝ) (L : ℝ),
            (∀ k, Measurable (w k)) → Measurable G →
            (∀ k p, 0 ≤ w k p ∧ w k p ≤ 1) → (∀ k, 0 < m k) → (∀ k, 0 < q k) →
            Tendsto (fun k => (∫ p, w k p * G p ∂μ) / q k) atTop (𝓝 L) →
            (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
              (∀ᶠ k in atTop, ∫ p, (if |G p| ≤ ε * (m k * q k) / 8 then w k p * G p else 0) ^ 2 ∂μ ≤
                A * (m k * (q k) ^ 2) / ((k : ℝ) + 1)) ∧
              Tendsto (fun k => ((∫ p, (if |G p| ≤ ε * (m k * q k) / 8 then w k p * G p else 0) ∂μ) -
                ∫ p, w k p * G p ∂μ) / q k) atTop (𝓝 0) ∧
              ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ i < m k,
                |G (S i ω)| ≤ ε * (m k * q k) / 8 ∨ w k (S i ω) = 0) →
            ∀ᵐ ω ∂P, Tendsto (fun k => (∑ i ∈ Finset.range (m k), w k (S i ω) * G (S i ω)) /
              (m k * q k)) atTop (𝓝 L) := by
          intro w G m q L hw hG hw01 hm hq br fo
          have hest : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
              |(∑ i ∈ Finset.range (m k), w k (S i ω) * G (S i ω)) / (m k * q k) -
                (∫ p, w k p * G p ∂μ) / q k| < 2 / ((j : ℝ) + 1) := by
            intro j
            let ε : ℝ := 1 / ((j : ℝ) + 1)
            have hε : 0 < ε := by dsimp [ε]; positivity
            obtain ⟨A, hA, hvar, dm, gh⟩ := fo ε hε
            let f := fun k p => if |G p| ≤ ε * (m k * q k) / 8 then w k p * G p else 0
            have hfm : ∀ k, Measurable (f k) := fun k => ((hw k).mul hG).ite
              (measurableSet_le hG.abs measurable_const) measurable_const
            have hfB : ∀ k p, |f k p| ≤ ε * (m k * q k) / 8 := by
              intro k p
              dsimp [f]
              split_ifs with hp
              · rw [abs_mul, abs_of_nonneg (hw01 k p).1]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 k p).2).trans hp
              · have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
                simp only [abs_zero]
                exact div_nonneg (mul_nonneg hε.le (mul_nonneg hmk.le (hq k).le)) (by norm_num)
            have hc := bi f m q A ε hfm hm hq hA hε hfB hvar
            have ht := (Metric.tendsto_nhds.mp dm) ε hε
            filter_upwards [hc, gh] with ω hω fv
            filter_upwards [hω, fv, ht] with k hk ez am
            have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
            have hmq : 0 < (m k : ℝ) * q k := mul_pos hmk (hq k)
            have hsum : (∑ i ∈ Finset.range (m k), f k (S i ω)) =
                ∑ i ∈ Finset.range (m k), w k (S i ω) * G (S i ω) := by
              apply Finset.sum_congr rfl
              intro i hi
              rcases ez i (Finset.mem_range.mp hi) with hle | dn
              · exact if_pos hle
              · simp [f, dn]
            have heq : ((∑ i ∈ Finset.range (m k), f k (S i ω)) - m k * ∫ p, f k p ∂μ) /
                (m k * q k) = (∑ i ∈ Finset.range (m k), f k (S i ω)) / (m k * q k) -
                  (∫ p, f k p ∂μ) / q k := by field_simp [hmk.ne', (hq k).ne']
            have hk' : |((∑ i ∈ Finset.range (m k), f k (S i ω)) - m k * ∫ p, f k p ∂μ) /
                (m k * q k)| < ε := by
              simpa only [abs_div, abs_of_pos hmq] using (div_lt_iff₀ hmq).mpr hk
            rw [heq, hsum] at hk'
            rw [Real.dist_eq, sub_zero] at am
            have heq' : ((∫ p, f k p ∂μ) - ∫ p, w k p * G p ∂μ) / q k =
                (∫ p, f k p ∂μ) / q k - (∫ p, w k p * G p ∂μ) / q k := sub_div _ _ _
            change |((∫ p, f k p ∂μ) - ∫ p, w k p * G p ∂μ) / q k| < ε at am
            rw [heq'] at am
            have hh := abs_sub_le ((∑ i ∈ Finset.range (m k), w k (S i ω) * G (S i ω)) / (m k * q k))
              ((∫ p, f k p ∂μ) / q k) ((∫ p, w k p * G p ∂μ) / q k)
            dsimp [ε] at hk' am
            simp only [div_eq_mul_inv] at hh hk' am ⊢
            linarith only [hh, hk', am]
          filter_upwards [ae_all_iff.mpr hest] with ω hω
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
          have hmN := (Metric.tendsto_nhds.mp br) (ε / 2) (by positivity)
          filter_upwards [hω j, hmN] with k hk hmK
          rw [Real.dist_eq] at hmK ⊢
          have hh := abs_sub_le ((∑ i ∈ Finset.range (m k), w k (S i ω) * G (S i ω)) / (m k * q k))
            ((∫ p, w k p * G p ∂μ) / q k) L
          simp only [div_eq_mul_inv] at hh hmK hk hj ⊢
          linarith only [hh, hk, hmK, hj]
        have al : ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧
            ∀ (u : EuclideanSpace ℝ (Fin dx)) (r t : ℝ), 0 < r → 0 ≤ t →
              μ.fst.real {x | dist x u ≤ r ∧ μ.fst.real (Metric.closedBall x (ρ * r)) < t} ≤ M * t := by
          intro ρ hρ
          obtain ⟨I, hI⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1).elim_finite_subcover
            (fun a : EuclideanSpace ℝ (Fin dx) => Metric.ball a (ρ / 4))
            (fun _ => Metric.isOpen_ball)
            (by intro x hx; exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (div_pos hρ (by norm_num))⟩)
          refine ⟨I.card, Nat.cast_nonneg _, ?_⟩
          intro u r t hr ht
          let E := {x | dist x u ≤ r ∧ μ.fst.real (Metric.closedBall x (ρ * r)) < t}
          let F := fun a => E ∩ Metric.ball (u + r • a) (r * (ρ / 4))
          have hsub : E ⊆ ⋃ a ∈ I, F a := by
            intro x hx
            have gy : ‖r⁻¹ • (x - u)‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
              apply (inv_mul_le_iff₀ hr).mpr
              simpa only [mul_one, dist_eq_norm] using hx.1
            have hmem : r⁻¹ • (x - u) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1 := by
              simpa only [Metric.mem_closedBall, dist_zero_right] using gy
            obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hI hmem)
            obtain ⟨haI, ha⟩ := Set.mem_iUnion.mp ha
            refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨haI, hx, ?_⟩⟩
            have heq : x - (u + r • a) = r • (r⁻¹ • (x - u) - a) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
              module
            rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
            exact mul_lt_mul_of_pos_left (Metric.mem_ball.mp ha) hr
          have hF : ∀ a ∈ I, μ.fst.real (F a) ≤ t := by
            intro a _
            by_cases hne : (F a).Nonempty
            swap
            · rw [Set.not_nonempty_iff_eq_empty.mp hne]
              simpa using ht
            obtain ⟨x, hx⟩ := hne
            have dl : F a ⊆ Metric.closedBall x (ρ * r) := by
              intro y hy
              have h1 := Metric.mem_ball.mp hx.2
              have h2 := Metric.mem_ball.mp hy.2
              have hh := dist_triangle y (u + r • a) x
              rw [dist_comm (u + r • a) x] at hh
              have hρr : 0 < ρ * r := mul_pos hρ hr
              rw [Metric.mem_closedBall]
              linarith only [h1, h2, hh, hρr]
            exact (measureReal_mono (μ := μ.fst) dl (measure_ne_top _ _)).trans hx.1.2.le
          calc
            _ ≤ μ.fst.real (⋃ a ∈ I, F a) := measureReal_mono (μ := μ.fst) hsub (measure_ne_top _ _)
            _ ≤ ∑ a ∈ I, μ.fst.real (F a) := measureReal_biUnion_finset_le I _
            _ ≤ ∑ a ∈ I, t := Finset.sum_le_sum hF
            _ = (I.card : ℝ) * t := by simp
        have ca : ∀ a b t : ℝ, 0 < a → 0 < b → 0 ≤ t → ∀ N : ℕ,
            (∑ k ∈ Finset.range N, if b * Real.exp (a * k) < t then (1 : ℝ) else 0) ≤
              1 + (max (Real.log t) 0 + |Real.log b|) / a := by
          intro a b t ha hb ht N
          let L := (max (Real.log t) 0 + |Real.log b|) / a
          have hL : 0 ≤ L := div_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _)) ha.le
          have hsub : ((Finset.range N).filter (fun k : ℕ => b * Real.exp (a * (k : ℝ)) < t)) ⊆ Finset.range ⌈L⌉₊ := by
            intro k hk
            have hp := (Finset.mem_filter.mp hk).2
            have im : 0 < t := (mul_pos hb (Real.exp_pos _)).trans hp
            apply Finset.mem_range.mpr
            apply Nat.lt_ceil.mpr
            apply (lt_div_iff₀ ha).mpr
            have hh : a * (k : ℝ) < Real.log t - Real.log b := by
              have he := Real.log_lt_log (mul_pos hb (Real.exp_pos _)) hp
              rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at he
              linarith
            have he : Real.log t - Real.log b ≤ max (Real.log t) 0 + |Real.log b| := by
              linarith only [le_max_left (Real.log t) 0, neg_le_abs (Real.log b)]
            nlinarith only [hh, he]
          calc
            _ = (((Finset.range N).filter (fun k : ℕ => b * Real.exp (a * (k : ℝ)) < t)).card : ℝ) := by simp
            _ ≤ (⌈L⌉₊ : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
            _ ≤ 1 + L := by linarith only [Nat.ceil_lt_add_one hL]
        have bo : ∀ (G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (r : ℕ → ℝ) (ρ a ε : ℝ), Measurable G → (∀ p, 0 ≤ G p) → Integrable G μ →
            Integrable (fun p => G p * max (Real.log (G p)) 0) μ →
            (∀ k, 0 < r k) → 0 < ρ → 0 < a → 0 < ε →
            ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ i < 2 ^ (k + 1),
              dist (S i ω).1 x ≤ r k →
              Real.exp (a * k) ≤ (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (ρ * r k)) →
              G (S i ω) ≤ ε * (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (ρ * r k)) := by
          intro G r ρ a ε hG hG0 hGI ab hr hρ ha hε
          obtain ⟨M, hM, dw⟩ := al ρ hρ
          let q := fun k (x : EuclideanSpace ℝ (Fin dx)) => μ.fst.real (Metric.closedBall x (ρ * r k))
          have hqm : ∀ k, Measurable (q k) := by
            intro k
            let F : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dx) → ℝ :=
              fun xy => if dist xy.2 xy.1 ≤ ρ * r k then 1 else 0
            have hFm : Measurable F := measurable_const.ite
              (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const) measurable_const
            have he : q k = fun x => ∫ y, F (x,y) ∂μ.fst := by
              funext x
              have hh := integral_indicator_one (μ := μ.fst) (s := Metric.closedBall x (ρ * r k)) measurableSet_closedBall
              simpa only [F, Set.indicator_apply, Metric.mem_closedBall, Pi.one_apply] using hh.symm
            rw [he]
            exact hFm.stronglyMeasurable.integral_prod_right'.measurable
          let T := fun k => {px : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
              EuclideanSpace ℝ (Fin dx) | dist px.2 px.1.1 ≤ r k ∧
              Real.exp (a * k) ≤ (2 : ℝ) ^ k * q k px.2 ∧ ε * (2 : ℝ) ^ k * q k px.2 < G px.1}
          have hTm : ∀ k, MeasurableSet (T k) := by
            intro k
            exact (measurableSet_le (measurable_snd.dist (measurable_fst.comp measurable_fst)) measurable_const).inter
              ((measurableSet_le measurable_const (measurable_const.mul ((hqm k).comp measurable_snd))).inter
                (measurableSet_lt (measurable_const.mul ((hqm k).comp measurable_snd)) (hG.comp measurable_fst)))
          have di : ∀ k p, μ.fst.real {x | (p,x) ∈ T k} ≤
              M / (ε * (2 : ℝ) ^ k) * (if ε * Real.exp (a * k) < G p then G p else 0) := by
            intro k p
            by_cases hp : ε * Real.exp (a * k) < G p
            · rw [if_pos hp]
              have hsub : {x | (p,x) ∈ T k} ⊆ {x | dist x p.1 ≤ r k ∧ q k x < G p / (ε * (2 : ℝ) ^ k)} := by
                intro x hx
                exact ⟨hx.1, (lt_div_iff₀ (by positivity)).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hx.2.2)⟩
              refine (measureReal_mono (μ := μ.fst) hsub (measure_ne_top _ _)).trans ?_
              have hh := dw p.1 (r k) (G p / (ε * (2 : ℝ) ^ k)) (hr k) (div_nonneg (hG0 p) (by positivity))
              refine hh.trans_eq ?_
              ring
            · have he : {x | (p,x) ∈ T k} = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro x hx
                have hh := mul_le_mul_of_nonneg_left hx.2.1 hε.le
                exact hp (lt_of_le_of_lt (by simpa only [mul_assoc] using hh) hx.2.2)
              simp [if_neg hp, he]
          have hTI : ∀ k, Integrable ((T k).indicator (fun _ => (1 : ℝ))) (μ.prod μ.fst) :=
            fun k => (integrable_const 1).indicator (hTm k)
          have bx : ∀ k, Integrable (fun p => μ.fst.real {x | (p,x) ∈ T k}) μ := by
            intro k
            have hh := (hTI k).integral_prod_left
            convert hh using 1
            funext p
            exact (integral_indicator_one ((hTm k).preimage (measurable_const.prodMk measurable_id))).symm
          have ew : ∀ k, (μ.prod μ.fst).real (T k) = ∫ p, μ.fst.real {x | (p,x) ∈ T k} ∂μ := by
            intro k
            rw [← integral_indicator_one (hTm k)]
            change (∫ z, (T k).indicator (fun _ => (1 : ℝ)) z ∂μ.prod μ.fst) = _
            rw [integral_prod _ (hTI k)]
            apply integral_congr_ae
            exact ae_of_all _ fun p => integral_indicator_one ((hTm k).preimage (measurable_const.prodMk measurable_id))
          let U := fun k => ⋃ i ∈ Finset.range (2 ^ (k + 1)), Prod.map (S i) id ⁻¹' T k
          have eb : ∀ k, (P.prod μ.fst).real (U k) ≤
              (2 * M / ε) * ∫ p, if ε * Real.exp (a * k) < G p then G p else 0 ∂μ := by
            intro k
            have hpre : ∀ i, (P.prod μ.fst).real (Prod.map (S i) id ⁻¹' T k) = (μ.prod μ.fst).real (T k) := by
              intro i
              have hSi : MeasurePreserving (S i) P μ := ⟨hS_meas i, hS_law i⟩
              have bg := hSi.prod (MeasurePreserving.id μ.fst)
              dsimp only [measureReal_def]
              rw [← bg.map_eq, Measure.map_apply bg.measurable (hTm k)]
            have fn := hGI.indicator (measurableSet_lt (measurable_const (a := ε * Real.exp (a * k))) hG)
            calc
              _ ≤ ∑ i ∈ Finset.range (2 ^ (k + 1)), (P.prod μ.fst).real (Prod.map (S i) id ⁻¹' T k) :=
                measureReal_biUnion_finset_le _ _
              _ = (2 : ℝ) ^ (k + 1) * (μ.prod μ.fst).real (T k) := by simp [hpre]
              _ ≤ (2 : ℝ) ^ (k + 1) * (M / (ε * (2 : ℝ) ^ k) *
                  ∫ p, if ε * Real.exp (a * k) < G p then G p else 0 ∂μ) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [ew, ← integral_const_mul]
                exact integral_mono (bx k) (fn.const_mul _) (di k)
              _ = _ := by rw [pow_succ]; field_simp <;> ring
          have hsum : Summable (fun k => (P.prod μ.fst).real (U k)) := by
            let B : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
              fun p => G p * (1 + (max (Real.log (G p)) 0 + |Real.log ε|) / a)
            have hBI : Integrable B μ := by
              dsimp [B]
              have hh := hGI.add ((ab.add (hGI.mul_const |Real.log ε|)).div_const a)
              exact hh.congr (ae_of_all _ fun p => by
                simp only [Pi.add_apply, Pi.div_apply, Pi.mul_apply]
                ring)
            apply summable_of_sum_range_le (fun k => measureReal_nonneg)
              (c := (2 * M / ε) * ∫ p, B p ∂μ)
            intro N
            calc
              _ ≤ ∑ k ∈ Finset.range N, (2 * M / ε) *
                  ∫ p, if ε * Real.exp (a * k) < G p then G p else 0 ∂μ := Finset.sum_le_sum fun k _ => eb k
              _ = (2 * M / ε) * ∫ p, ∑ k ∈ Finset.range N,
                  (if ε * Real.exp (a * k) < G p then G p else 0) ∂μ := by
                rw [← Finset.mul_sum, integral_finsetSum]
                intro k _
                exact hGI.indicator (measurableSet_lt measurable_const hG)
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have ie : Integrable (fun p => ∑ k ∈ Finset.range N,
                    if ε * Real.exp (a * k) < G p then G p else 0) μ := by
                  apply integrable_finsetSum
                  intro k _
                  exact hGI.indicator (measurableSet_lt measurable_const hG)
                apply integral_mono ie hBI
                intro p
                have hh := mul_le_mul_of_nonneg_left (ca a ε (G p) ha hε (hG0 p) N) (hG0 p)
                dsimp [B]
                convert hh using 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _
                split_ifs <;> ring
          have hfin : (∑' k, (P.prod μ.fst) (U k)) ≠ ∞ := by
            simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
          have hs : ∀ᵐ z ∂μ.fst.prod P, ∀ᶠ k in atTop, z.swap ∉ U k :=
            (Measure.measurePreserving_swap (μ := μ.fst) (ν := P)).quasiMeasurePreserving.ae (ae_eventually_notMem hfin)
          filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
          filter_upwards [hx] with ω hω
          filter_upwards [hω] with k hk i hi ay bq
          by_contra hnot
          apply hk
          refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, ?_⟩⟩
          change dist x (S i ω).1 ≤ r k ∧ Real.exp (a * k) ≤ (2 : ℝ) ^ k * q k x ∧
            ε * (2 : ℝ) ^ k * q k x < G (S i ω)
          exact ⟨by simpa only [dist_comm] using ay, bq, lt_of_not_ge hnot⟩
        let φ : ℝ → ℝ := fun a => match K with
          | .naive => 1
          | .epanechnikov => 1 - a ^ 2
          | .tricubic => (1 - a ^ 3) ^ 3
        have bm : Continuous φ := by cases K <;> dsimp [φ] <;> fun_prop
        have ds : φ 0 = 1 := by cases K <;> norm_num [φ]
        have hφ01 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ φ a ∧ φ a ≤ 1 := by
          intro a ha ha1
          cases K with
          | naive => norm_num [φ]
          | epanechnikov =>
            dsimp [φ]
            have hh := pow_le_one₀ ha ha1 (n := 2)
            constructor <;> nlinarith only [hh, sq_nonneg a]
          | tricubic =>
            dsimp [φ]
            have hh := pow_le_one₀ ha ha1 (n := 3)
            have hh0 : 0 ≤ 1 - a ^ 3 := by linarith
            exact ⟨pow_nonneg hh0 _, pow_le_one₀ hh0 (sub_le_self _ (pow_nonneg ha _))⟩
        have cg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → φ b ≤ φ a := by
          intro a b ha hab hb
          cases K with
          | naive => exact le_rfl
          | epanechnikov =>
            dsimp [φ]
            have hh := pow_le_pow_left₀ ha hab 2
            linarith
          | tricubic =>
            dsimp [φ]
            have hb0 : 0 ≤ b := ha.trans hab
            have hp := pow_le_pow_left₀ ha hab 3
            have hb3 := pow_le_one₀ hb0 hb (n := 3)
            exact pow_le_pow_left₀ (by linarith) (by linarith) 3
        let κ := fun (x : EuclideanSpace ℝ (Fin dx)) (r : ℝ) (y : EuclideanSpace ℝ (Fin dx)) =>
          kernel K (r⁻¹ • (y - x))
        have hκeq : ∀ x r y, 0 < r → κ x r y =
            if dist y x ≤ r then φ (dist y x / r) else 0 := by
          intro x r y hr
          have he : ‖r⁻¹ • (y - x)‖ = dist y x / r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm]
            ring
          dsimp [κ, kernel]
          rw [he]
          have he' : dist y x / r ≤ 1 ↔ dist y x ≤ r := by
            rw [div_le_iff₀ hr, one_mul]
          simp only [he', φ]
          rfl
        have ah : ∀ x r, 0 < r → Measurable (κ x r) := by
          intro x r hr
          have heq : κ x r = fun y => if dist y x ≤ r then φ (dist y x / r) else 0 :=
            funext fun y => hκeq x r y hr
          rw [heq]
          exact (bm.measurable.comp ((measurable_id.dist measurable_const).div_const r)).ite
            (measurableSet_le (measurable_id.dist measurable_const) measurable_const) measurable_const
        have hκ01 : ∀ x r y, 0 < r → 0 ≤ κ x r y ∧ κ x r y ≤ 1 := by
          intro x r y hr
          rw [hκeq x r y hr]
          split_ifs with hy
          · exact hφ01 _ (div_nonneg dist_nonneg hr.le) ((div_le_one hr).mpr hy)
          · norm_num
        have eg : ∀ (x : EuclideanSpace ℝ (Fin dx)) (r t : ℝ), 0 < r → 0 < t → t < 1 →
            ∃ R : ℝ, 0 < R ∧ R ≤ r ∧ {y | t ≤ κ x r y} = Metric.closedBall x R := by
          intro x r t hr ht ht1
          let E : Set ℝ := Set.Icc 0 r ∩ {a | t ≤ φ (a / r)}
          have hE : IsCompact E := isCompact_Icc.inter_right
            (isClosed_le continuous_const (bm.comp (continuous_id.div_const r)))
          have dn : (0 : ℝ) ∈ E := by simp [E, hr.le, ds, ht1.le]
          obtain ⟨R, hR, hmax⟩ := hE.exists_isMaxOn ⟨0, dn⟩ continuous_id.continuousOn
          have hRp : 0 < R := by
            have hlim : Tendsto (fun a : ℝ => φ (a / r)) (𝓝 0) (𝓝 1) := by
              simpa only [Function.comp_def, id_eq, zero_div, ds] using (bm.comp (continuous_id.div_const r)).tendsto 0
            have hev := hlim.eventually (lt_mem_nhds ht1)
            obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hev
            let a := min (r / 2) (η / 2)
            have ha : 0 < a := lt_min (by positivity) (by positivity)
            have har : a ≤ r := (min_le_left _ _).trans (by linarith)
            have haη : dist a 0 < η := by
              rw [Real.dist_eq, sub_zero, abs_of_pos ha]
              exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
            have haE : a ∈ E := ⟨⟨ha.le, har⟩, (hη' haη).le⟩
            exact ha.trans_le (hmax haE)
          refine ⟨R, hRp, hR.1.2, ?_⟩
          ext y
          rw [Set.mem_setOf_eq, Metric.mem_closedBall, hκeq x r y hr]
          constructor
          · intro hy
            have hyr : dist y x ≤ r := by
              by_contra hn
              rw [if_neg hn] at hy
              exact (not_le.mpr ht) hy
            rw [if_pos hyr] at hy
            exact hmax ⟨⟨dist_nonneg, hyr⟩, hy⟩
          · intro hy
            rw [if_pos (hy.trans hR.1.2)]
            exact hR.2.trans (cg _ _ (div_nonneg dist_nonneg hr.le)
              ((div_le_div_iff_of_pos_right hr).mpr hy) ((div_le_one hr).mpr hR.1.2))
        have cr : ∀ (ν ρ : Measure (EuclideanSpace ℝ (Fin dx)))
            (x : EuclideanSpace ℝ (Fin dx)) (r : ℝ) (b : ℝ≥0∞), 0 < r → b ≠ ∞ →
            (∀ s : ℝ, 0 < s → s ≤ r → ν (Metric.closedBall x s) ≤ b * ρ (Metric.closedBall x s)) →
            (∫⁻ y, ENNReal.ofReal (κ x r y) ∂ν) ≤ b * ∫⁻ y, ENNReal.ofReal (κ x r y) ∂ρ := by
          intro ν ρ x r b hr hb bz
          rw [lintegral_eq_lintegral_meas_le ν (ae_of_all _ fun y => (hκ01 x r y hr).1)
              (ah x r hr).aemeasurable,
            lintegral_eq_lintegral_meas_le ρ (ae_of_all _ fun y => (hκ01 x r y hr).1)
              (ah x r hr).aemeasurable,
            ← lintegral_const_mul' b _ hb]
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 1).filter_mono
              (ae_restrict_le)] with t ht htne
          by_cases ht1 : t < 1
          · obtain ⟨R, hR, hRr, fb⟩ := eg x r t hr ht ht1
            rw [fb]
            exact bz R hR hRr
          · have he : {y | t ≤ κ x r y} = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro y hy
              have hh := (hκ01 x r y hr).2
              have ht' : 1 < t := lt_of_le_of_ne (le_of_not_gt ht1) (Ne.symm htne)
              exact (not_le.mpr ht') (hy.trans hh)
            simp [he]
        have fu : (1 / 8 : ℝ) ≤ φ (1 / 2) := by cases K <;> norm_num [φ]
        have dq : ∀ x r y, 0 < r → dist y x ≤ r / 2 → (1 / 8 : ℝ) ≤ κ x r y := by
          intro x r y hr hy
          rw [hκeq x r y hr, if_pos (hy.trans (by linarith))]
          apply fu.trans
          apply cg _ _ (div_nonneg dist_nonneg hr.le) _ (by norm_num)
          exact (div_le_iff₀ hr).mpr (by linarith)
        have bb : ∀ x r, 0 < r → Integrable (κ x r) μ.fst := by
          intro x r hr
          apply Integrable.of_bound (ah x r hr).aestronglyMeasurable 1
          exact ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 x r y hr).1]
            exact (hκ01 x r y hr).2
        have et : ∀ x ∈ μ.fst.support, ∀ r : ℝ, 0 < r → 0 < ∫ y, κ x r y ∂μ.fst := by
          intro x hx r hr
          apply (integral_pos_iff_support_of_nonneg (fun y => (hκ01 x r y hr).1) (bb x r hr)).mpr
          have hh : 0 < μ.fst (Metric.closedBall x (r / 2)) :=
            (Measure.mem_support_iff_forall x).mp hx _ (Metric.closedBall_mem_nhds _ (by positivity))
          apply hh.trans_le (measure_mono ?_)
          intro y hy
          exact ne_of_gt (lt_of_lt_of_le (by norm_num) (dq x r y hr (Metric.mem_closedBall.mp hy)))
        have fs : ∀ f : EuclideanSpace ℝ (Fin dx) → ℝ, Integrable f μ.fst →
            ∀ᵐ x ∂μ.fst, Tendsto
              (fun r : ℝ => (∫ y, κ x r y * f y ∂μ.fst) / (∫ y, κ x r y ∂μ.fst))
              (𝓝[>] 0) (𝓝 (f x)) := by
          intro f hf
          have hd := (Besicovitch.vitaliFamily μ.fst).ae_tendsto_average_norm_sub hf.locallyIntegrable
          filter_upwards [hd, μ.fst.support_mem_ae] with x hx hxS
          have fc := hx.comp (Besicovitch.tendsto_filterAt μ.fst x)
          have hg : Integrable (fun y => |f y - f x|) μ.fst := (hf.sub (integrable_const _)).abs
          let ν := μ.fst.withDensity (fun y => ENNReal.ofReal |f y - f x|)
          have hgm : AEMeasurable (fun y => ENNReal.ofReal |f y - f x|) μ.fst := hg.aemeasurable.ennreal_ofReal
          have ft : ∀ r : ℝ, ν (Metric.closedBall x r) =
              ENNReal.ofReal (∫ y in Metric.closedBall x r, |f y - f x| ∂μ.fst) := by
            intro r
            rw [withDensity_apply _ measurableSet_closedBall]
            exact (ofReal_integral_eq_lintegral_ofReal hg.integrableOn
              (ae_of_all _ fun y => abs_nonneg _)).symm
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hε2 : 0 < ε / 2 := by positivity
          have hev := fc.eventually (gt_mem_nhds hε2)
          obtain ⟨η, hη, hη'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
          filter_upwards [Ioc_mem_nhdsGT hη] with r hr
          have bz : ∀ s : ℝ, 0 < s → s ≤ r → ν (Metric.closedBall x s) ≤
              ENNReal.ofReal (ε / 2) * μ.fst (Metric.closedBall x s) := by
            intro s hs hsr
            have hμs : 0 < μ.fst.real (Metric.closedBall x s) := ENNReal.toReal_pos
              ((Measure.mem_support_iff_forall x).mp hxS _ (Metric.closedBall_mem_nhds _ hs)).ne'
              (measure_ne_top _ _)
            have hh := hη' ⟨hs, hsr.trans hr.2⟩
            change (⨍ y in Metric.closedBall x s, ‖f y - f x‖ ∂μ.fst) < ε / 2 at hh
            simp only [setAverage_eq, smul_eq_mul, Real.norm_eq_abs, ← div_eq_inv_mul] at hh
            have hi := (div_lt_iff₀ hμs).mp hh
            rw [ft]
            have he : ENNReal.ofReal (ε / 2) * μ.fst (Metric.closedBall x s) =
                ENNReal.ofReal ((ε / 2) * μ.fst.real (Metric.closedBall x s)) := by
              rw [ENNReal.ofReal_mul hε2.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            rw [he]
            exact ENNReal.ofReal_le_ofReal hi.le
          have hc := cr ν μ.fst x r (ENNReal.ofReal (ε / 2)) hr.1 ENNReal.ofReal_ne_top bz
          have hgκ : Integrable (fun y => κ x r y * |f y - f x|) μ.fst := by
            apply hg.bdd_mul (ah x r hr.1).aestronglyMeasurable
            exact ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 x r y hr.1).1]
              exact (hκ01 x r y hr.1).2
          have hνκ : (∫⁻ y, ENNReal.ofReal (κ x r y) ∂ν) =
              ENNReal.ofReal (∫ y, κ x r y * |f y - f x| ∂μ.fst) := by
            rw [lintegral_withDensity_eq_lintegral_mul₀ hgm (ah x r hr.1).ennreal_ofReal.aemeasurable]
            rw [ofReal_integral_eq_lintegral_ofReal hgκ (ae_of_all _ fun y =>
              mul_nonneg (hκ01 x r y hr.1).1 (abs_nonneg _))]
            apply lintegral_congr
            intro y
            rw [Pi.mul_apply, ENNReal.ofReal_mul (hκ01 x r y hr.1).1]
            exact mul_comm _ _
          have hμκ : (∫⁻ y, ENNReal.ofReal (κ x r y) ∂μ.fst) =
              ENNReal.ofReal (∫ y, κ x r y ∂μ.fst) :=
            (ofReal_integral_eq_lintegral_ofReal (bb x r hr.1)
              (ae_of_all _ fun y => (hκ01 x r y hr.1).1)).symm
          rw [hνκ, hμκ, ← ENNReal.ofReal_mul hε2.le] at hc
          have ia : ∫ y, κ x r y * |f y - f x| ∂μ.fst ≤
              ε / 2 * ∫ y, κ x r y ∂μ.fst :=
            (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε2.le
              (integral_nonneg fun y => (hκ01 x r y hr.1).1))).mp hc
          have hκf : Integrable (fun y => κ x r y * f y) μ.fst := by
            apply hf.bdd_mul (ah x r hr.1).aestronglyMeasurable
            exact ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 x r y hr.1).1]
              exact (hκ01 x r y hr.1).2
          have ak := et x hxS r hr.1
          rw [Real.dist_eq, div_sub' ak.ne', abs_div, abs_of_pos ak, div_lt_iff₀ ak]
          have gk : (∫ y, κ x r y * f y ∂μ.fst) - (∫ y, κ x r y ∂μ.fst) * f x =
              ∫ y, κ x r y * (f y - f x) ∂μ.fst := by
            calc
              _ = (∫ y, κ x r y * f y ∂μ.fst) - ∫ y, κ x r y * f x ∂μ.fst := by
                rw [integral_mul_const]
              _ = ∫ y, (κ x r y * f y - κ x r y * f x) ∂μ.fst :=
                (integral_sub hκf ((bb x r hr.1).mul_const _)).symm
              _ = _ := by
                congr 1
                ext y
                ring
          rw [gk]
          have habs : |∫ y, κ x r y * (f y - f x) ∂μ.fst| ≤
              ∫ y, κ x r y * |f y - f x| ∂μ.fst := by
            convert norm_integral_le_integral_norm (fun y => κ x r y * (f y - f x)) using 1
            · exact (Real.norm_eq_abs _).symm
            · congr 1
              ext y
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ01 x r y hr.1).1]
          exact habs.trans_lt (ia.trans_lt (by nlinarith only [hε, ak]))
        have dr : ∀ g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Integrable g μ → ∀ x r, 0 < r → Integrable (fun p => κ x r p.1 * g p) μ := by
          intro g hg x r hr
          apply hg.bdd_mul ((ah x r hr).comp measurable_fst).aestronglyMeasurable
          exact ae_of_all _ fun p => by
            change ‖κ x r p.1‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 x r p.1 hr).1]
            exact (hκ01 x r p.1 hr).2
        have ap : ∀ g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Integrable g μ → ∀ᵐ x ∂μ.fst, Tendsto
              (fun r : ℝ => (∫ p, κ x r p.1 * g p ∂μ) / (∫ y, κ x r y ∂μ.fst))
              (𝓝[>] 0) (𝓝 (∫ y, g (x,y) ∂μ.condKernel x)) := by
          intro g hg
          let fg := fun x => ∫ y, g (x,y) ∂μ.condKernel x
          have hfg : Integrable fg μ.fst := hg.integral_condKernel
          have he : ∀ x r, 0 < r → (∫ p, κ x r p.1 * g p ∂μ) =
              ∫ y, κ x r y * fg y ∂μ.fst := by
            intro x r hr
            have hi : Integrable (fun p => κ x r p.1 * g p) (μ.fst ⊗ₘ μ.condKernel) := by
              rw [μ.disintegrate μ.condKernel]
              exact dr g hg x r hr
            conv_lhs => rw [← μ.disintegrate μ.condKernel]
            rw [Measure.integral_compProd hi]
            apply integral_congr_ae
            exact ae_of_all _ fun y => by simpa only [fg] using
              (integral_const_mul (κ x r y) (fun z => g (y,z)) (μ := μ.condKernel y))
          filter_upwards [fs fg hfg] with x hx
          apply hx.congr'
          filter_upwards [self_mem_nhdsWithin] with r hr
          rw [he x r hr]
        have cf : ∀ x r s y, 0 < r → r ≤ s → κ x r y ≤ κ x s y := by
          intro x r s y hr hrs
          have hs : 0 < s := hr.trans_le hrs
          rw [hκeq x r y hr, hκeq x s y hs]
          by_cases hyr : dist y x ≤ r
          · rw [if_pos hyr, if_pos (hyr.trans hrs)]
            exact cg _ _ (div_nonneg dist_nonneg hs.le)
              (div_le_div_of_nonneg_left dist_nonneg hr hrs) ((div_le_one hr).mpr hyr)
          · rw [if_neg hyr]
            split_ifs with hys
            · exact (hφ01 _ (div_nonneg dist_nonneg hs.le) ((div_le_one hs).mpr hys)).1
            · exact le_rfl
        have cl : ∀ x r, 0 < r → μ.fst.real (Metric.closedBall x (r / 2)) / 8 ≤
            ∫ y, κ x r y ∂μ.fst := by
          intro x r hr
          let g := (Metric.closedBall x (r / 2)).indicator (1 : EuclideanSpace ℝ (Fin dx) → ℝ)
          have hg : Integrable g μ.fst := (integrable_const 1).indicator measurableSet_closedBall
          calc
            _ = ∫ y, (1 / 8 : ℝ) * g y ∂μ.fst := by
              rw [integral_const_mul, integral_indicator_one measurableSet_closedBall]
              ring
            _ ≤ _ := by
              apply integral_mono (hg.const_mul _) (bb x r hr)
              intro y
              by_cases hy : y ∈ Metric.closedBall x (r / 2)
              · simp only [g, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
                exact dq x r y hr (Metric.mem_closedBall.mp hy)
              · simp only [g, Set.indicator_of_notMem hy, mul_zero]
                exact (hκ01 x r y hr).1
        let b := fun n : ℕ => bandwidth C δ (max n 1)
        have aa : ∀ n, 0 < b n := by
          intro n
          exact mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))) _)
        have ar : Antitone b := by
          intro n m hnm
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
          · exact_mod_cast max_le_max_right 1 hnm
          · exact neg_nonpos.mpr hδ.le
        have cw : Tendsto b atTop (𝓝 0) := by
          have hmax : Tendsto (fun n : ℕ => ((max n 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => le_max_left n 1) tendsto_id)
          simpa only [b, bandwidth, mul_zero] using
            (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hδ).comp hmax) :
              Tendsto (fun n => C * ((max n 1 : ℕ) : ℝ) ^ (-δ)) atTop (𝓝 (C * 0)))
        let q := fun (x : EuclideanSpace ℝ (Fin dx)) n => ∫ y, κ x (b n) y ∂μ.fst
        have bu : ∀ x ∈ μ.fst.support, ∀ n, 0 < q x n := fun x hx n => et x hx _ (aa n)
        have bk : ∀ x, Antitone (q x) := by
          intro x n m hnm
          exact integral_mono (bb x _ (aa m)) (bb x _ (aa n))
            (fun y => cf x _ _ y (aa m) (ar hnm))
        have hql1 : ∀ x n, q x n ≤ 1 := by
          intro x n
          exact (integral_mono (bb x _ (aa n)) (integrable_const 1)
            (fun y => (hκ01 x _ y (aa n)).2)).trans_eq (by simp)
        have hdim : δ * (dx : ℝ) < 1 := by
          have hd : (0 : ℝ) < dx := Nat.cast_pos.mpr hdx
          have hh := (lt_div_iff₀ hd).mp hbandwidth
          linarith only [hh]
        let γ : ℝ := (1 + δ * dx) / 2
        have hγ0 : 0 < γ := by dsimp [γ]; positivity
        have hγ1 : γ < 1 := by dsimp [γ]; linarith only [hdim]
        have hγδ : δ * (dx : ℝ) < γ := by dsimp [γ]; linarith only [hdim]
        have bd : ∀ᵐ x ∂μ.fst, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ) ≤ μ.fst.real (Metric.closedBall x (b n / 2)) / 8 := by
          let vol := (volume : Measure (EuclideanSpace ℝ (Fin dx)))
          let V := vol.real (Metric.ball 0 1)
          have hV : 0 < V := ENNReal.toReal_pos
            (Metric.measure_ball_pos vol (0 : EuclideanSpace ℝ (Fin dx)) zero_lt_one).ne' measure_ball_lt_top.ne
          have hbr : Tendsto (fun n => b n / 2) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using cw.div_const 2, Eventually.of_forall fun n => div_pos (aa n) two_pos⟩
          filter_upwards [Besicovitch.ae_tendsto_rnDeriv vol μ.fst, Measure.rnDeriv_lt_top vol μ.fst,
            μ.fst.support_mem_ae] with x hx hfin hsup
          let M := (vol.rnDeriv μ.fst x).toReal + 1
          have hM : 0 < M := by dsimp [M]; positivity
          have hlim := (ENNReal.tendsto_toReal hfin.ne).comp (hx.comp hbr)
          have ag : ∀ᶠ n in atTop,
              vol.real (Metric.closedBall x (b n / 2)) / μ.fst.real (Metric.closedBall x (b n / 2)) < M := by
            have hh := hlim.eventually (gt_mem_nhds (lt_add_one (vol.rnDeriv μ.fst x).toReal))
            simpa only [Function.comp_def, ENNReal.toReal_div, measureReal_def] using hh
          let D := (C / 2) ^ dx * V / (8 * M)
          have hD : 0 < D := by dsimp [D]; positivity
          have gn : Tendsto (fun n : ℕ => (n : ℝ) ^ (γ - δ * dx)) atTop atTop :=
            (tendsto_rpow_atTop (sub_pos.mpr hγδ)).comp tendsto_natCast_atTop_atTop
          filter_upwards [ag, gn.eventually (eventually_ge_atTop (1 / D)), eventually_ge_atTop 1]
            with n hn cc hn1
          have ad : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have bq : 0 < μ.fst.real (Metric.closedBall x (b n / 2)) := ENNReal.toReal_pos
            ((Measure.mem_support_iff_forall x).mp hsup _ (Metric.closedBall_mem_nhds _ (div_pos (aa n) two_pos))).ne'
            (measure_ne_top _ _)
          have hvol : vol.real (Metric.closedBall x (b n / 2)) = (b n / 2) ^ dx * V := by
            simpa only [finrank_euclideanSpace, Fintype.card_fin] using
              (Measure.addHaar_real_closedBall vol x (div_nonneg (aa n).le (by norm_num)))
          have hpow : (b n / 2) ^ dx = (C / 2) ^ dx * (n : ℝ) ^ (-(δ * dx)) := by
            have he : b n / 2 = (C / 2) * (n : ℝ) ^ (-δ) := by
              dsimp [b, bandwidth]
              rw [max_eq_left hn1]
              ring
            rw [he, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ)) dx, ← Real.rpow_mul ad.le]
            congr 2
            ring
          have ga : D * (n : ℝ) ^ (-(δ * dx)) ≤ μ.fst.real (Metric.closedBall x (b n / 2)) / 8 := by
            have h1 := (div_lt_iff₀ bq).mp hn
            rw [hvol, hpow] at h1
            dsimp [D]
            rw [div_mul_eq_mul_div]
            apply (div_le_iff₀ (mul_pos (by norm_num) hM)).mpr
            nlinarith only [h1, hM]
          have cc' : 1 ≤ D * (n : ℝ) ^ (γ - δ * dx) := by
            have hh := (div_le_iff₀ hD).mp cc
            simpa only [mul_comm] using hh
          have dk := mul_le_mul_of_nonneg_right cc' (Real.rpow_nonneg ad.le (-γ))
          rw [one_mul, mul_assoc, ← Real.rpow_add ad] at dk
          have he : γ - δ * (dx : ℝ) + -γ = -(δ * dx) := by ring
          rw [he] at dk
          exact dk.trans ga
        have fk : ∀ᵐ x ∂μ.fst, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ) ≤ q x n := by
          filter_upwards [bd] with x hx
          filter_upwards [hx] with n hn
          exact hn.trans (cl x (b n) (aa n))
        have bw : ∀ B t : ℝ, 1 < B → 0 ≤ t → t ≤ B →
            t ^ 2 ≤ (2 * B / Real.log B) * (1 + t * max (Real.log t) 0) := by
          intro B t hB ht htB
          have hBp : 0 < B := lt_trans zero_lt_one hB
          have hlog : 0 < Real.log B := Real.log_pos hB
          have da : t ≤ 1 + t * max (Real.log t) 0 := by
            by_cases ht1 : t ≤ 1
            · have hh : 0 ≤ t * max (Real.log t) 0 := mul_nonneg ht (le_max_right _ _)
              linarith
            · have htp : 0 < t := lt_trans zero_lt_one (lt_of_not_ge ht1)
              have hh := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos htp) ht
              rw [mul_sub, mul_one, mul_inv_cancel₀ htp.ne'] at hh
              have hh' := mul_le_mul_of_nonneg_left (le_max_left (Real.log t) 0) ht
              linarith
          have cx : 0 ≤ 2 * B / Real.log B := by positivity
          by_cases hts : t ≤ Real.sqrt B
          · have gp : Real.log B ≤ 2 * Real.sqrt B := by
              have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hBp)
              rw [Real.log_sqrt hBp.le] at hh
              linarith
            have hs : Real.sqrt B ≤ 2 * B / Real.log B := by
              apply (le_div_iff₀ hlog).mpr
              have hh := mul_le_mul_of_nonneg_left gp (Real.sqrt_nonneg B)
              nlinarith only [hh, Real.sq_sqrt hBp.le]
            calc
              t ^ 2 ≤ Real.sqrt B * t := by nlinarith only [mul_le_mul_of_nonneg_right hts ht]
              _ ≤ (2 * B / Real.log B) * t := mul_le_mul_of_nonneg_right hs ht
              _ ≤ _ := mul_le_mul_of_nonneg_left da cx
          · have htp : 0 < t := (Real.sqrt_pos.mpr hBp).trans (lt_of_not_ge hts)
            have hh := Real.log_le_log (Real.sqrt_pos.mpr hBp) (le_of_not_ge hts)
            rw [Real.log_sqrt hBp.le] at hh
            have hh' : Real.log B / 2 ≤ max (Real.log t) 0 := hh.trans (le_max_left _ _)
            have gs : B * t ≤ (2 * B / Real.log B) * (t * max (Real.log t) 0) := by
              rw [div_mul_eq_mul_div]
              apply (le_div_iff₀ hlog).mpr
              nlinarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hBp.le ht)]
            have hsq : t ^ 2 ≤ B * t := by nlinarith only [mul_le_mul_of_nonneg_right htB ht]
            exact hsq.trans (gs.trans (mul_le_mul_of_nonneg_left (by linarith) cx))
        have bl : ∀ (w : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ)
            (m : ℕ → ℕ) (v : ℕ → ℝ) (L c : ℝ),
            (∀ k, Measurable (w k)) → Measurable G → Integrable G μ →
            Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ →
            (∀ k p, 0 ≤ w k p ∧ w k p ≤ 1) → (∀ k, 0 < m k) → (∀ k, 0 < v k) →
            0 < L → 0 < c →
            (∀ᶠ k in atTop, ∫ p, w k p * (1 + |G p| * max (Real.log |G p|) 0) ∂μ ≤ L * v k) →
            (∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ≤ Real.log ((m k : ℝ) * v k)) →
            ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
              (∀ᶠ k in atTop, ∫ p, (if |G p| ≤ ε * (m k * v k) / 8 then w k p * G p else 0) ^ 2 ∂μ ≤
                A * (m k * (v k) ^ 2) / ((k : ℝ) + 1)) ∧
              Tendsto (fun k => ((∫ p, (if |G p| ≤ ε * (m k * v k) / 8 then w k p * G p else 0) ∂μ) -
                ∫ p, w k p * G p ∂μ) / v k) atTop (𝓝 0) := by
          intro w G m v L c hw hG hGI ab hw01 hm hv hL hc hmoment bv ε hε
          let H := fun p => 1 + |G p| * max (Real.log |G p|) 0
          let B := fun k => ε * (m k * v k) / 8
          let f := fun k p => if |G p| ≤ B k then w k p * G p else 0
          have hHI : Integrable H μ := (integrable_const 1).add ab
          have hH0 : ∀ p, 0 ≤ H p := fun p => by dsimp [H]; positivity
          have hBp : ∀ k, 0 < B k := by
            intro k
            dsimp [B]
            have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
            exact div_pos (mul_pos hε (mul_pos hmk (hv k))) (by norm_num)
          have hWI : ∀ k, Integrable (fun p => w k p * G p) μ := by
            intro k
            apply hGI.bdd_mul (hw k).aestronglyMeasurable
            exact ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hw01 k p).1]; exact (hw01 k p).2
          have hWHI : ∀ k, Integrable (fun p => w k p * H p) μ := by
            intro k
            apply hHI.bdd_mul (hw k).aestronglyMeasurable
            exact ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hw01 k p).1]; exact (hw01 k p).2
          have hfi : ∀ k, Integrable (f k) μ := by
            intro k
            apply Integrable.of_bound (((hw k).mul hG).ite
              (measurableSet_le hG.abs measurable_const) measurable_const).aestronglyMeasurable (B k)
            exact ae_of_all _ fun p => by
              rw [Real.norm_eq_abs]
              dsimp [f]
              split_ifs with hp
              · rw [abs_mul, abs_of_nonneg (hw01 k p).1]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 k p).2).trans hp
              · simpa only [abs_zero] using (hBp k).le
          have ek : Tendsto (fun k : ℕ => (c / 2) * ((k : ℝ) + 1)) atTop atTop :=
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
          have bp : ∀ᶠ k : ℕ in atTop, c / 2 * ((k : ℝ) + 1) ≤ Real.log (B k) := by
            filter_upwards [bv, ek.eventually (eventually_ge_atTop (-Real.log (ε / 8)))] with k hk hk'
            have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
            have he : B k = (ε / 8) * ((m k : ℝ) * v k) := by dsimp [B]; ring
            rw [he, Real.log_mul (by positivity : ε / 8 ≠ 0) (mul_pos hmk (hv k)).ne']
            linarith only [hk, hk']
          have aq : Tendsto (fun k => Real.log (B k)) atTop atTop :=
            tendsto_atTop_mono' atTop bp ek
          have az : ∀ᶠ k : ℕ in atTop, 1 < B k ∧ c / 2 * ((k : ℝ) + 1) ≤ Real.log (B k) ∧
              (∫ p, w k p * H p ∂μ ≤ L * v k) := by
            filter_upwards [aq.eventually (eventually_gt_atTop (0 : ℝ)), bp, hmoment]
              with k hk hk' hk''
            exact ⟨(Real.log_pos_iff (hBp k).le).mp hk, hk', hk''⟩
          let A := ε * L / (2 * c)
          refine ⟨A, by dsimp [A]; positivity, ?_, ?_⟩
          · filter_upwards [az] with k hk
            have df : 0 < Real.log (B k) := Real.log_pos hk.1
            have ei : 0 ≤ 2 * B k / Real.log (B k) :=
              div_nonneg (mul_nonneg zero_le_two (hBp k).le) df.le
            have cd : ∀ p, (f k p) ^ 2 ≤ (2 * B k / Real.log (B k)) * (w k p * H p) := by
              intro p
              dsimp only [f]
              split_ifs with hp
              · have hsq := bw (B k) |G p| hk.1 (abs_nonneg _) hp
                have hw2 : (w k p) ^ 2 ≤ w k p := by nlinarith only [(hw01 k p).1, (hw01 k p).2]
                have h1 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (G p))
                have h2 := mul_le_mul_of_nonneg_left hsq (hw01 k p).1
                dsimp [H]
                rw [sq_abs] at h2
                nlinarith only [h1, h2]
              · have hh := mul_nonneg ei (mul_nonneg (hw01 k p).1 (hH0 p))
                simpa only [zero_pow (by decide : 2 ≠ 0)] using hh
            calc
              _ ≤ ∫ p, (2 * B k / Real.log (B k)) * (w k p * H p) ∂μ :=
                integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) ((hWHI k).const_mul _)
                  (ae_of_all _ cd)
              _ = (2 * B k / Real.log (B k)) * ∫ p, w k p * H p ∂μ := integral_const_mul _ _
              _ ≤ (2 * B k / Real.log (B k)) * (L * v k) := mul_le_mul_of_nonneg_left hk.2.2 ei
              _ ≤ (2 * B k / (c / 2 * ((k : ℝ) + 1))) * (L * v k) := by
                apply mul_le_mul_of_nonneg_right _ (mul_pos hL (hv k)).le
                exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hBp k).le)
                  (mul_pos (div_pos hc two_pos) (by positivity)) hk.2.1
              _ = _ := by dsimp [A, B]; field_simp [hc.ne'] <;> ring
          · have ag : ∀ᶠ k in atTop, |((∫ p, f k p ∂μ) - ∫ p, w k p * G p ∂μ) / v k| ≤
                L / Real.log (B k) := by
              filter_upwards [az] with k hk
              have df := Real.log_pos hk.1
              have cd : ∀ p, |f k p - w k p * G p| ≤ (1 / Real.log (B k)) * (w k p * H p) := by
                intro p
                dsimp only [f]
                split_ifs with hp
                · rw [sub_self, abs_zero]
                  exact mul_nonneg (by positivity) (mul_nonneg (hw01 k p).1 (hH0 p))
                · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (hw01 k p).1]
                  have dv : B k ≤ |G p| := (lt_of_not_ge hp).le
                  have gq := Real.log_le_log (hBp k) dv
                  have hh := mul_le_mul_of_nonneg_left (gq.trans (le_max_left (Real.log |G p|) 0)) (abs_nonneg (G p))
                  have hh' : |G p| * Real.log (B k) ≤ H p := by dsimp [H]; linarith only [hh]
                  have hh'' := mul_le_mul_of_nonneg_left hh' (hw01 k p).1
                  rw [one_div, ← div_eq_inv_mul]
                  apply (le_div_iff₀ df).mpr
                  nlinarith only [hh'']
              have habs : |(∫ p, f k p ∂μ) - ∫ p, w k p * G p ∂μ| ≤ L * v k / Real.log (B k) := by
                rw [← integral_sub (hfi k) (hWI k)]
                have hh := norm_integral_le_integral_norm (μ := μ) (fun p => f k p - w k p * G p)
                simp only [Real.norm_eq_abs] at hh
                refine hh.trans ?_
                have be := integral_mono ((hfi k).sub (hWI k)).abs ((hWHI k).const_mul (1 / Real.log (B k))) cd
                rw [integral_const_mul] at be
                refine be.trans ?_
                have hh' := mul_le_mul_of_nonneg_left hk.2.2 (show 0 ≤ 1 / Real.log (B k) by positivity)
                simpa only [one_div, ← div_eq_inv_mul] using hh'
              rw [abs_div, abs_of_pos (hv k)]
              refine (div_le_div_of_nonneg_right habs (hv k).le).trans_eq ?_
              field_simp [(hv k).ne']
            have ht : Tendsto (fun k => L / Real.log (B k)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop aq
            rw [Metric.tendsto_nhds]
            intro η hη
            filter_upwards [ag, (Metric.tendsto_nhds.mp ht) η hη] with k hk hk'
            rw [Real.dist_eq, sub_zero] at hk' ⊢
            exact hk.trans_lt ((le_abs_self _).trans_lt hk')
        have go : ∀ (q : ℕ → ℝ) (a : ℝ) (n0 : ℕ),
            (∀ n, 0 < q n) → (∀ n, q n ≤ 1) → Antitone q → 1 < a → 1 ≤ n0 →
            (∀ n, n0 ≤ n → (n : ℝ) ^ (-γ) ≤ q n) →
            ∃ n m : ℕ → ℕ,
              (∀ k : ℕ, n0 ≤ n k ∧ n k ≤ m k ∧ (m k : ℝ) ≤ a * n k ∧ q (n k) ≤ a * q (m k)) ∧
              (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ≤ Real.log ((n k : ℝ) * q (m k))) ∧
              (∀ k0 N, n (k0 + 1) ≤ N → ∃ k, k0 ≤ k ∧ n k ≤ N ∧ N ≤ m k) := by
          intro q a n0 hq hq1 hqa ha hn0 bv
          let A := fun N : ℕ => (N : ℝ) / q N
          have cs : Monotone A := by
            intro N M hNM
            apply (div_le_div_iff₀ (hq N) (hq M)).mpr
            exact mul_le_mul (Nat.cast_le.mpr hNM) (hqa hNM) (hq M).le (Nat.cast_nonneg _)
          have hAN : ∀ N : ℕ, (N : ℝ) ≤ A N := by
            intro N
            apply (le_div_iff₀ (hq N)).mpr
            exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hq1 N)
          have hex : ∀ k : ℕ, ∃ N : ℕ, n0 ≤ N ∧ a ^ k ≤ A N := by
            intro k
            obtain ⟨N, hN⟩ := exists_nat_ge (a ^ k)
            refine ⟨max n0 N, le_max_left _ _, hN.trans ?_⟩
            exact (Nat.cast_le.mpr (le_max_right _ _)).trans (hAN _)
          let n := fun k : ℕ => Nat.find (hex k)
          have hn : ∀ k, n0 ≤ n k ∧ a ^ k ≤ A (n k) := fun k => Nat.find_spec (hex k)
          have gx : ∀ k N, n0 ≤ N → N < n k → A N < a ^ k := by
            intro k N hN hNk
            exact lt_of_not_ge (fun h => Nat.find_min (hex k) hNk ⟨hN, h⟩)
          have hnle : ∀ k N, n0 ≤ N → a ^ k ≤ A N → n k ≤ N := by
            intro k N hN hA
            exact Nat.find_min' (hex k) ⟨hN, hA⟩
          have ik : Monotone n := by
            intro k j hkj
            exact hnle k (n j) (hn j).1 ((pow_le_pow_right₀ ha.le hkj).trans (hn j).2)
          let m := fun k => max (n k) (n (k + 1) - 1)
          have hnm : ∀ k, n k ≤ m k := fun k => le_max_left _ _
          have ad : ∀ k, (0 : ℝ) < n k := fun k => Nat.cast_pos.mpr (hn0.trans (hn k).1)
          have dg : ∀ k, (0 : ℝ) < m k := fun k => (ad k).trans_le (Nat.cast_le.mpr (hnm k))
          have hrat : ∀ k, (m k : ℝ) ≤ a * n k ∧ q (n k) ≤ a * q (m k) := by
            intro k
            by_cases eo : n (k + 1) ≤ n k
            · have hm : m k = n k := max_eq_left (by omega)
              rw [hm]
              exact ⟨le_mul_of_one_le_left (ad k).le ha.le, le_mul_of_one_le_left (hq _).le ha.le⟩
            · have hm : m k = n (k + 1) - 1 := max_eq_right (by omega)
              have hmlt : m k < n (k + 1) := by
                rw [hm]
                have := hn0.trans (hn (k + 1)).1
                omega
              have hAm : A (m k) < a ^ (k + 1) := gx (k + 1) _ ((hn k).1.trans (hnm k)) hmlt
              have ch : A (m k) < a * A (n k) := by
                have hh := mul_le_mul_of_nonneg_left (hn k).2 (lt_trans zero_lt_one ha).le
                rw [pow_succ] at hAm
                nlinarith only [hAm, hh]
              have ax : (m k : ℝ) * q (n k) < a * n k * q (m k) := by
                dsimp [A] at ch
                rw [← mul_div_assoc] at ch
                apply (div_lt_div_iff₀ (hq _) (hq _)).mp at ch
                nlinarith only [ch]
              have hqn := hqa (hnm k)
              constructor
              · apply le_of_lt
                apply (mul_lt_mul_iff_right₀ (hq (m k))).mp
                simpa only [mul_comm, mul_left_comm, mul_assoc] using
                  (mul_le_mul_of_nonneg_left hqn (dg k).le).trans_lt ax
              · apply le_of_lt
                apply (mul_lt_mul_iff_left₀ (ad k)).mp
                have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnm k) : (n k : ℝ) ≤ m k) (hq (n k)).le
                nlinarith only [hh, ax]
          have em : ∀ N, n0 ≤ N → -γ * Real.log N ≤ Real.log (q N) := by
            intro N hN
            have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (hn0.trans hN)
            have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp _) (bv N hN)
            rwa [Real.log_rpow hNp] at hh
          have gr : ∀ k, (Real.log a / (1 + γ)) * k ≤ Real.log (n k) := by
            intro k
            have hh := Real.log_le_log (pow_pos (lt_trans zero_lt_one ha) _) (hn k).2
            rw [Real.log_pow, Real.log_div (ad k).ne' (hq _).ne'] at hh
            have gz := em (n k) (hn k).1
            have he : (Real.log a / (1 + γ)) * k = ((k : ℝ) * Real.log a) / (1 + γ) := by ring
            rw [he]
            apply (div_le_iff₀ (show 0 < 1 + γ by positivity)).mpr
            nlinarith only [hh, gz]
          let c := (1 - γ) * Real.log a / (2 * (1 + γ))
          have hc : 0 < c := div_pos (mul_pos (sub_pos.mpr hγ1) (Real.log_pos ha)) (by positivity)
          have bg : ∀ k, 2 * c * k - γ * Real.log a ≤ Real.log ((n k : ℝ) * q (m k)) := by
            intro k
            have hmle := (hrat k).1
            have el := Real.log_le_log (dg k) hmle
            rw [Real.log_mul (lt_trans zero_lt_one ha).ne' (ad k).ne'] at el
            have hqm := em (m k) ((hn k).1.trans (hnm k))
            rw [Real.log_mul (ad k).ne' (hq _).ne']
            have hln := mul_le_mul_of_nonneg_left (gr k) (sub_pos.mpr hγ1).le
            have hcm : 2 * c = (1 - γ) * (Real.log a / (1 + γ)) := by dsimp [c]; field_simp [show 1 + γ ≠ 0 by positivity] <;> ring
            rw [hcm]
            have hml := mul_le_mul_of_nonneg_left el hγ0.le
            nlinarith only [hln, hml, hqm]
          have ai : ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ≤ Real.log ((n k : ℝ) * q (m k)) := by
            have hev : ∀ᶠ k : ℕ in atTop, (γ * Real.log a + c) / c ≤ k :=
              tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
            filter_upwards [hev] with k hk
            have hh := (div_le_iff₀ hc).mp hk
            linarith only [hh, bg k]
          refine ⟨n, m, fun k => ⟨(hn k).1, hnm k, (hrat k).1, (hrat k).2⟩,
            ⟨c, hc, ai⟩, ?_⟩
          intro k0 N hN
          have hN0 : n0 ≤ N := (hn (k0 + 1)).1.trans hN
          have hAN1 : 1 ≤ A N := (Nat.one_le_cast.mpr (hn0.trans hN0)).trans (hAN N)
          obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near hAN1 ha
          have hnkN := hnle k N hN0 hklo
          have ij : N < n (k + 1) := by
            by_contra hh
            have eo := (hn (k + 1)).2.trans (cs (le_of_not_gt hh))
            exact (not_le.mpr hkhi) eo
          have hkk : k0 ≤ k := by
            by_contra hh
            have hp : a ^ (k + 1) ≤ a ^ (k0 + 1) := pow_le_pow_right₀ ha.le (by omega)
            have eu := (hn (k0 + 1)).2.trans (cs hN)
            exact (not_le.mpr hkhi) (hp.trans eu)
          exact ⟨k, hkk, hnkN, le_trans (by omega) (le_max_right _ _)⟩
        have cv : ∀ G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Measurable G → Integrable G μ → Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ →
            ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
              N ≤ M → M ≤ 2 * N → ∀ i < M, dist (S i ω).1 x ≤ b N →
                |G (S i ω)| ≤ ε * N * q x M := by
          intro G hG hGI ab
          let R := fun k : ℕ => (2 : ℝ) ^ δ * b (2 ^ k)
          let ρ := (2 : ℝ) ^ (-δ) / (2 * (2 : ℝ) ^ δ)
          let α := (1 - γ) / 2 * Real.log 2
          have hρ : 0 < ρ := by dsimp [ρ]; positivity
          have hα : 0 < α := mul_pos (by positivity) (Real.log_pos (by norm_num))
          have hR : ∀ k, 0 < R k := fun k => mul_pos (Real.rpow_pos_of_pos two_pos _) (aa _)
          have de : ∀ k, ρ * R k = b (2 ^ (k + 1)) / 2 := by
            intro k
            have hn : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by norm_num)
            have hn' : 1 ≤ (2 : ℕ) ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
            dsimp [ρ, R, b, bandwidth]
            rw [max_eq_left hn, max_eq_left hn', Nat.cast_pow, Nat.cast_pow]
            norm_num only [Nat.cast_ofNat]
            rw [pow_succ, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ k) zero_le_two]
            field_simp [(Real.rpow_pos_of_pos two_pos δ).ne'] <;> ring
          have ea : ∀ N k : ℕ, 1 ≤ N → 2 ^ k ≤ 2 * N → b N ≤ R k := by
            intro N k hN hk
            have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have hk' : (2 : ℝ) ^ k / 2 ≤ N := by
              apply (div_le_iff₀ two_pos).mpr
              have gc : (2 : ℝ) ^ k ≤ 2 * (N : ℝ) := by exact_mod_cast hk
              linarith only [gc]
            have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 : ℝ) ^ k / 2) hk' (neg_nonpos.mpr hδ.le)
            have hn : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by norm_num)
            dsimp [b, bandwidth, R]
            rw [max_eq_left hN, max_eq_left hn, Nat.cast_pow]
            norm_num only [Nat.cast_ofNat]
            calc
              _ ≤ C * (((2 : ℝ) ^ k / 2) ^ (-δ)) := mul_le_mul_of_nonneg_left hp hC.le
              _ = _ := by
                rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg two_pos.le δ]
                field_simp <;> ring
          have cp : ∀ᵐ x ∂μ.fst, ∀ᶠ k : ℕ in atTop, Real.exp (α * k) ≤
              (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (ρ * R k)) := by
            have hseq : Tendsto (fun k : ℕ => (2 : ℕ) ^ (k + 1)) atTop atTop := by
              exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat 1)
            filter_upwards [bd] with x hx
            have hx' := hseq.eventually hx
            have hlin : Tendsto (fun k : ℕ => α * k) atTop atTop :=
              tendsto_natCast_atTop_atTop.const_mul_atTop hα
            filter_upwards [hx', hlin.eventually (eventually_ge_atTop (γ * Real.log 2 - Real.log 8))] with k hk hk'
            have ff : 0 < μ.fst.real (Metric.closedBall x (b (2 ^ (k + 1)) / 2)) := by
              have hh : 0 < (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by positivity) _
              linarith
            have hmul : (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ (-γ) * 8 ≤
                μ.fst.real (Metric.closedBall x (b (2 ^ (k + 1)) / 2)) := by linarith only [hk]
            have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)) hmul
            rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow (by positivity), Nat.cast_pow] at hlog
            norm_num only [Nat.cast_ofNat] at hlog
            rw [Real.log_pow] at hlog
            rw [de k]
            have bg : 0 < (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (b (2 ^ (k + 1)) / 2)) := by positivity
            apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log bg)
            rw [Real.log_mul (by positivity) ff.ne', Real.log_pow]
            dsimp [α] at hk' ⊢
            push_cast at hlog
            nlinarith only [hlog, hk']
          have hj : ∀ j : ℕ, ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ i < 2 ^ (k + 1),
              dist (S i ω).1 x ≤ R k → Real.exp (α * k) ≤
                (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (ρ * R k)) →
              |G (S i ω)| ≤ (1 / ((j : ℝ) + 1) / 16) * (2 : ℝ) ^ k *
                μ.fst.real (Metric.closedBall x (ρ * R k)) := by
            intro j
            exact bo (fun p => |G p|) R ρ α _ hG.abs (fun p => abs_nonneg _) hGI.abs
              (by simpa only [abs_abs] using ab) hR hρ hα (by positivity)
          filter_upwards [ae_all_iff.mpr hj, cp, μ.fst.support_mem_ae] with x hx bq hxS
          have hω : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k in atTop, ∀ i < 2 ^ (k + 1),
              dist (S i ω).1 x ≤ R k → Real.exp (α * k) ≤
                (2 : ℝ) ^ k * μ.fst.real (Metric.closedBall x (ρ * R k)) →
              |G (S i ω)| ≤ (1 / ((j : ℝ) + 1) / 16) * (2 : ℝ) ^ k *
                μ.fst.real (Metric.closedBall x (ρ * R k)) := ae_all_iff.mpr hx
          filter_upwards [hω] with ω hω
          intro ε hε
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
          obtain ⟨k0, hk0⟩ := eventually_atTop.mp ((hω j).and bq)
          filter_upwards [eventually_ge_atTop (2 ^ (k0 + 1))] with N hN M hNM hMN i hi ay
          have hN1 : 1 ≤ N := (Nat.one_le_pow _ 2 (by norm_num)).trans hN
          have hM1 : 1 ≤ M := hN1.trans hNM
          obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ M by exact_mod_cast hM1) (by norm_num : (1 : ℝ) < 2)
          have hklo' : (2 : ℕ) ^ k ≤ M := by exact_mod_cast hklo
          have hkhi' : M < (2 : ℕ) ^ (k + 1) := by exact_mod_cast hkhi
          have hkk : k0 ≤ k := by
            by_contra hh
            have hp : (2 : ℕ) ^ (k + 1) ≤ 2 ^ (k0 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hRk : dist (S i ω).1 x ≤ R k := ay.trans (ea N k hN1 (hklo'.trans hMN))
          have du := (hk0 k hkk).1 i (hi.trans hkhi') hRk (hk0 k hkk).2
          have fh : μ.fst.real (Metric.closedBall x (ρ * R k)) ≤ 8 * q x M := by
            rw [de k]
            have hrad : b (2 ^ (k + 1)) / 2 ≤ b M / 2 := div_le_div_of_nonneg_right
              (ar hkhi'.le) (by norm_num)
            have be : μ.fst.real (Metric.closedBall x (b (2 ^ (k + 1)) / 2)) ≤
                μ.fst.real (Metric.closedBall x (b M / 2)) :=
              measureReal_mono (μ := μ.fst) (Metric.closedBall_subset_closedBall hrad) (measure_ne_top _ _)
            have hq := cl x (b M) (aa M)
            change μ.fst.real (Metric.closedBall x (b M / 2)) / 8 ≤ q x M at hq
            linarith only [be, hq]
          have h2kN : (2 : ℝ) ^ k ≤ 2 * N := by exact_mod_cast hklo'.trans hMN
          have hqM := bu x hxS M
          have hεj : 0 < 1 / ((j : ℝ) + 1) := by positivity
          have gu := mul_le_mul_of_nonneg_left fh (show 0 ≤ (1 / ((j : ℝ) + 1) / 16) * (2 : ℝ) ^ k by positivity)
          have gv := mul_le_mul_of_nonneg_right h2kN (show 0 ≤ (1 / ((j : ℝ) + 1) / 2) * q x M by positivity)
          have gw := mul_le_mul_of_nonneg_right hj.le (show 0 ≤ (N : ℝ) * q x M by positivity)
          nlinarith only [du, gu, gv, gw]
        have bf : ∀ G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Measurable G → (∀ p, 0 ≤ G p) → Integrable G μ →
            Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ →
            ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P, Tendsto
              (fun N => (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) / (N * q x N))
              atTop (𝓝 (∫ y, G (x,y) ∂μ.condKernel x)) := by
          intro G hG hG0 hGI ab
          let H := fun p => 1 + |G p| * max (Real.log |G p|) 0
          have hHI : Integrable H μ := (integrable_const 1).add ab
          have hbt : Tendsto b atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨cw, Eventually.of_forall aa⟩
          filter_upwards [ap G hGI, ap H hHI, fk, cv G hG hGI ab,
            μ.fst.support_mem_ae] with x hxG hxH fr fq hxS
          let F := ∫ y, G (x,y) ∂μ.condKernel x
          have hF : 0 ≤ F := integral_nonneg fun y => hG0 (x,y)
          have hq := bu x hxS
          have br : Tendsto (fun N => (∫ p, κ x (b N) p.1 * G p ∂μ) / q x N) atTop (𝓝 F) :=
            hxG.comp hbt
          let L := |∫ y, H (x,y) ∂μ.condKernel x| + 1
          have hL : 0 < L := by dsimp [L]; positivity
          have hmoment : ∀ᶠ N in atTop, ∫ p, κ x (b N) p.1 * H p ∂μ ≤ L * q x N := by
            have hh := (hxH.comp hbt).eventually (gt_mem_nhds (show (∫ y, H (x,y) ∂μ.condKernel x) < L by
              dsimp [L]; linarith only [le_abs_self (∫ y, H (x,y) ∂μ.condKernel x)]))
            filter_upwards [hh] with N hN
            exact ((div_lt_iff₀ (hq N)).mp hN).le
          obtain ⟨n0, hn0⟩ := eventually_atTop.mp fr
          let nstart := max n0 1
          have bj : 1 ≤ nstart := le_max_right _ _
          have bv : ∀ N, nstart ≤ N → (N : ℝ) ^ (-γ) ≤ q x N :=
            fun N hN => hn0 N ((le_max_left _ _).trans hN)
          have ec : ∀ j : ℕ, ∀ᵐ ω ∂P, ∃ n m : ℕ → ℕ,
              (∀ k, nstart ≤ n k ∧ n k ≤ m k ∧ (m k : ℝ) ≤ (1 + 1 / ((j : ℝ) + 1)) * n k ∧
                q x (n k) ≤ (1 + 1 / ((j : ℝ) + 1)) * q x (m k)) ∧
              (∀ k0 N, n (k0 + 1) ≤ N → ∃ k, k0 ≤ k ∧ n k ≤ N ∧ N ≤ m k) ∧
              Tendsto (fun k => (∑ i ∈ Finset.range (n k), κ x (b (m k)) (S i ω).1 * G (S i ω)) /
                (n k * q x (m k))) atTop (𝓝 F) ∧
              Tendsto (fun k => (∑ i ∈ Finset.range (m k), κ x (b (n k)) (S i ω).1 * G (S i ω)) /
                (m k * q x (n k))) atTop (𝓝 F) := by
            intro j
            let a := 1 + 1 / ((j : ℝ) + 1)
            have ha : 1 < a := by
              dsimp [a]
              exact lt_add_of_pos_right _ (by positivity)
            have ha2 : a ≤ 2 := by
              dsimp [a]
              have hh : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (show 0 < (j : ℝ) + 1 by positivity)).mpr
                (by linarith only [Nat.cast_nonneg (α := ℝ) j])
              linarith
            obtain ⟨n, m, af, ⟨c, hc, ai⟩, aw⟩ :=
              go (q x) a nstart hq (hql1 x) (bk x) ha bj bv
            have ad : ∀ k, 0 < n k := fun k => bj.trans (af k).1
            have dg : ∀ k, 0 < m k := fun k => (ad k).trans_le (af k).2.1
            have hnm : ∀ k, n k ≤ m k := fun k => (af k).2.1
            have hmn2 : ∀ k, m k ≤ 2 * n k := by
              intro k
              have hh := (af k).2.2.1.trans (mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg (n k)))
              exact_mod_cast hh
            have gd : Tendsto (fun k : ℕ => c * ((k : ℝ) + 1)) atTop atTop :=
              (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop hc
            have aq : Tendsto (fun k => Real.log ((n k : ℝ) * q x (m k))) atTop atTop :=
              tendsto_atTop_mono' atTop ai gd
            have dh : Tendsto (fun k => (n k : ℝ) * q x (m k)) atTop atTop := by
              have hh := Real.tendsto_exp_atTop.comp aq
              simpa only [Function.comp_def, Real.exp_log (mul_pos (Nat.cast_pos.mpr (ad _)) (hq _))] using hh
            have ep : Tendsto n atTop atTop := by
              apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
              exact tendsto_atTop_mono (fun k => mul_le_of_le_one_right (Nat.cast_nonneg _) (hql1 x (m k))) dh
            have ax : ∀ l t : ℕ → ℕ,
                (∀ k, n k ≤ l k ∧ l k ≤ m k) → (∀ k, n k ≤ t k ∧ t k ≤ m k) →
                ∀ᵐ ω ∂P, Tendsto
                  (fun k => (∑ i ∈ Finset.range (l k), κ x (b (t k)) (S i ω).1 * G (S i ω)) /
                    (l k * q x (t k))) atTop (𝓝 F) := by
              intro l t hl ht
              have en : ∀ k, 0 < l k := fun k => (ad k).trans_le (hl k).1
              have er : Tendsto t atTop atTop := tendsto_atTop_mono (fun k => (ht k).1) ep
              have bt : ∀ k, (n k : ℝ) * q x (m k) ≤ (l k : ℝ) * q x (t k) := by
                intro k
                exact mul_le_mul (Nat.cast_le.mpr (hl k).1) (bk x (ht k).2) (hq _).le (Nat.cast_nonneg _)
              have ai' : ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ≤ Real.log ((l k : ℝ) * q x (t k)) := by
                filter_upwards [ai] with k hk
                exact hk.trans (Real.log_le_log (mul_pos (Nat.cast_pos.mpr (ad k)) (hq _)) (bt k))
              apply ib (fun k p => κ x (b (t k)) p.1) G l (fun k => q x (t k)) F
                (fun k => (ah x _ (aa _)).comp measurable_fst) hG
                (fun k p => hκ01 x _ p.1 (aa _)) en (fun k => hq _) (br.comp er)
              intro ε hε
              obtain ⟨A, hA, hvar, dm⟩ := bl (fun k p => κ x (b (t k)) p.1) G l
                (fun k => q x (t k)) L c
                (fun k => (ah x _ (aa _)).comp measurable_fst) hG hGI ab
                (fun k p => hκ01 x _ p.1 (aa _)) en (fun k => hq _) hL hc
                (er.eventually hmoment) ai' ε hε
              refine ⟨A, hA, hvar, dm, ?_⟩
              filter_upwards [fq] with ω hω
              filter_upwards [ep.eventually (hω (ε / 8) (by positivity))] with k hk i hi
              by_cases hz : κ x (b (t k)) (S i ω).1 = 0
              · exact Or.inr hz
              · left
                have ay : dist (S i ω).1 x ≤ b (t k) := by
                  by_contra hh
                  apply hz
                  rw [hκeq x _ _ (aa _), if_neg hh]
                have ay' := ay.trans (ar (ht k).1)
                have ag := hk (m k) (hnm k) (hmn2 k) i (hi.trans_le (hl k).2) ay'
                have ag' := mul_le_mul_of_nonneg_left (bt k) (show 0 ≤ ε / 8 by positivity)
                have he : ε * ((l k : ℝ) * q x (t k)) / 8 = (ε / 8) * ((l k : ℝ) * q x (t k)) := by ring
                rw [he]
                exact ag.trans (by simpa only [mul_assoc] using ag')
            have hlo := ax n m (fun k => ⟨le_rfl, hnm k⟩) (fun k => ⟨hnm k, le_rfl⟩)
            have hup := ax m n (fun k => ⟨hnm k, le_rfl⟩) (fun k => ⟨le_rfl, hnm k⟩)
            filter_upwards [hlo, hup] with ω hωlo hωup
            exact ⟨n, m, af, aw, hωlo, hωup⟩
          filter_upwards [ae_all_iff.mpr ec] with ω hω
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / (12 * (F + 1)) by positivity)
          obtain ⟨n, m, af, aw, hlo, hup⟩ := hω j
          let a := 1 + 1 / ((j : ℝ) + 1)
          let η := ε / 12
          have hη : 0 < η := by dsimp [η]; positivity
          have he0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
          have he1 : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (show 0 < (j : ℝ) + 1 by positivity)).mpr
                (by linarith only [Nat.cast_nonneg (α := ℝ) j])
          have ha0 : 0 < a := by dsimp [a]; positivity
          have ha1 : 1 ≤ a := by dsimp [a]; linarith
          have ha4 : a ^ 2 ≤ 4 := by dsimp [a]; nlinarith only [he0, he1]
          have hδF : (a ^ 2 - 1) * F < ε / 4 := by
            have hh := (lt_div_iff₀ (show 0 < 12 * (F + 1) by positivity)).mp hj
            dsimp [a]
            nlinarith only [hh, he0, he1, hF, mul_nonneg (sub_nonneg.mpr he1) (mul_nonneg he0.le hF)]
          have fp : a ^ 2 * (F + η) < F + ε := by
            dsimp [η]
            nlinarith only [hδF, ha4, hε]
          have fd : (F - ε) * a ^ 2 < F - η := by
            dsimp [η]
            nlinarith only [hδF, hε, one_le_pow₀ ha1 (n := 2)]
          obtain ⟨k0, hk0⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp hlo) η hη).and
            ((Metric.tendsto_nhds.mp hup) η hη))
          filter_upwards [eventually_ge_atTop (n (k0 + 1))] with N hN
          obtain ⟨k, hk, hnN, hNm⟩ := aw k0 N hN
          have hn1 : 1 ≤ n k := bj.trans (af k).1
          have hN1 : 1 ≤ N := hn1.trans hnN
          have fj : (0 : ℝ) < n k := Nat.cast_pos.mpr hn1
          have cu : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
          have fi : (0 : ℝ) < m k := cu.trans_le (Nat.cast_le.mpr hNm)
          have hnq : 0 < (n k : ℝ) * q x (m k) := mul_pos fj (hq _)
          have hmq : 0 < (m k : ℝ) * q x (n k) := mul_pos fi (hq _)
          have hNq : 0 < (N : ℝ) * q x N := mul_pos cu (hq _)
          have gi : (n k : ℝ) * q x (m k) ≤ (N : ℝ) * q x N :=
            mul_le_mul (Nat.cast_le.mpr hnN) (bk x hNm) (hq _).le (Nat.cast_nonneg _)
          have gj : (N : ℝ) * q x N ≤ (m k : ℝ) * q x (n k) :=
            mul_le_mul (Nat.cast_le.mpr hNm) (bk x hnN) (hq _).le (Nat.cast_nonneg _)
          have ej : (m k : ℝ) * q x (n k) ≤ a ^ 2 * ((n k : ℝ) * q x (m k)) := by
            have hh := mul_le_mul (af k).2.2.1 (af k).2.2.2 (hq _).le (by positivity : 0 ≤ a * n k)
            nlinarith only [hh]
          have fl : (∑ i ∈ Finset.range (n k), κ x (b (m k)) (S i ω).1 * G (S i ω)) ≤
              ∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω) := by
            calc
              _ ≤ ∑ i ∈ Finset.range (n k), κ x (b N) (S i ω).1 * G (S i ω) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_right (cf x _ _ _ (aa _) (ar hNm)) (hG0 _)
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
                (fun i _ _ => mul_nonneg (hκ01 x _ _ (aa _)).1 (hG0 _))
          have fm : (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) ≤
              ∑ i ∈ Finset.range (m k), κ x (b (n k)) (S i ω).1 * G (S i ω) := by
            calc
              _ ≤ ∑ i ∈ Finset.range N, κ x (b (n k)) (S i ω).1 * G (S i ω) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_right (cf x _ _ _ (aa _) (ar hnN)) (hG0 _)
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNm)
                (fun i _ _ => mul_nonneg (hκ01 x _ _ (aa _)).1 (hG0 _))
          have hloK := (hk0 k hk).1
          have hupK := (hk0 k hk).2
          rw [Real.dist_eq, abs_lt] at hloK hupK
          have hlo' : (F - η) * ((n k : ℝ) * q x (m k)) <
              ∑ i ∈ Finset.range (n k), κ x (b (m k)) (S i ω).1 * G (S i ω) :=
            (lt_div_iff₀ hnq).mp (by linarith only [hloK.1])
          have hup' : (∑ i ∈ Finset.range (m k), κ x (b (n k)) (S i ω).1 * G (S i ω)) <
              (F + η) * ((m k : ℝ) * q x (n k)) := (div_lt_iff₀ hmq).mp (by linarith only [hupK.2])
          rw [Real.dist_eq, abs_lt]
          constructor
          · have dc : (F - ε) * ((N : ℝ) * q x N) <
                ∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω) := by
              by_cases dj : F < ε
              · have ic : 0 ≤ ∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω) :=
                  Finset.sum_nonneg fun i _ => mul_nonneg (hκ01 x _ _ (aa _)).1 (hG0 _)
                nlinarith only [dj, hNq, ic]
              · have hh1 := mul_le_mul_of_nonneg_left (gj.trans ej) (sub_nonneg.mpr (le_of_not_gt dj))
                have hh2 := mul_lt_mul_of_pos_right fd hnq
                nlinarith only [hh1, hh2, hlo', fl]
            have hh := (lt_div_iff₀ hNq).mpr dc
            linarith only [hh]
          · have hh1 := mul_le_mul_of_nonneg_left ej (show 0 ≤ F + η by positivity)
            have hh2 := mul_lt_mul_of_pos_right fp hNq
            have hh3 := mul_le_mul_of_nonneg_left gi (show 0 ≤ a ^ 2 * (F + η) by positivity)
            have dc : (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) <
                (F + ε) * ((N : ℝ) * q x N) := by nlinarith only [fm, hup', hh1, hh2, hh3]
            have hh := (div_lt_iff₀ hNq).mpr dc
            linarith only [hh]
        have ef : ∀ G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Measurable G → Integrable G μ → Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ →
            ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P, Tendsto
              (fun N => (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) / (N * q x N))
              atTop (𝓝 (∫ y, G (x,y) ∂μ.condKernel x)) := by
          intro G hG hGI ab
          let Gp := fun p => max (G p) 0
          let Gn := fun p => max (-G p) 0
          have hGpm : Measurable Gp := hG.max measurable_const
          have hGnm : Measurable Gn := hG.neg.max measurable_const
          have hGpI : Integrable Gp μ := hGI.pos_part
          have hGnI : Integrable Gn μ := hGI.neg_part
          have ao : ∀ f : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
              Measurable f → (∀ p, |f p| = |G p| ∨ f p = 0) →
              Integrable (fun p => |f p| * max (Real.log |f p|) 0) μ := by
            intro f hf he
            apply Integrable.mono' ab (by fun_prop)
            exact ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _))]
              rcases he p with heq | hz
              · rw [heq]
              · simp only [hz, abs_zero, zero_mul]
                positivity
          have hGpL := ao Gp hGpm (fun p => by
            by_cases hp : 0 ≤ G p
            · left; simp [Gp, max_eq_left hp]
            · right; exact max_eq_right (le_of_not_ge hp))
          have hGnL := ao Gn hGnm (fun p => by
            by_cases hp : G p ≤ 0
            · left; simp [Gn, max_eq_left (neg_nonneg.mpr hp)]
            · right; exact max_eq_right (by linarith))
          have ck : ∀ p, Gp p - Gn p = G p := by
            intro p
            by_cases hp : 0 ≤ G p
            · simp [Gp, Gn, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
            · have hp' : G p ≤ 0 := (lt_of_not_ge hp).le
              simp [Gp, Gn, max_eq_right hp', max_eq_left (neg_nonneg.mpr hp')]
          filter_upwards [bf Gp hGpm (fun p => le_max_right _ _) hGpI hGpL,
            bf Gn hGnm (fun p => le_max_right _ _) hGnI hGnL,
            hGpI.condKernel_ae, hGnI.condKernel_ae] with x hxp hxn hIp hIn
          filter_upwards [hxp, hxn] with ω hωp hωn
          have hh := hωp.sub hωn
          have br : (∫ y, Gp (x,y) ∂μ.condKernel x) - (∫ y, Gn (x,y) ∂μ.condKernel x) =
              ∫ y, G (x,y) ∂μ.condKernel x := by
            rw [← integral_sub hIp hIn]
            exact integral_congr_ae (ae_of_all _ fun y => ck (x,y))
          rw [br] at hh
          apply hh.congr'
          exact Eventually.of_forall fun N => by
            dsimp only
            rw [← sub_div, ← Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [← mul_sub, ck]
        have cm : ∀ r : ℝ, 0 < r → Measurable
            (fun xy : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dx) => κ xy.1 r xy.2) := by
          intro r hr
          have he : (fun xy : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dx) => κ xy.1 r xy.2) =
              fun xy => if dist xy.2 xy.1 ≤ r then φ (dist xy.2 xy.1 / r) else 0 :=
            funext fun xy => hκeq xy.1 r xy.2 hr
          rw [he]
          exact (bm.measurable.comp ((measurable_snd.dist measurable_fst).div_const r)).ite
            (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const) measurable_const
        have hqm : ∀ N, Measurable (fun x => q x N) := by
          intro N
          exact (cm (b N) (aa N)).stronglyMeasurable.integral_prod_right'.measurable
        have hraw : ∀ G : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Measurable G → Integrable G μ → Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ →
            ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst, Tendsto
              (fun N => (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) / (N * q x N))
              atTop (𝓝 (∫ y, G (x,y) ∂μ.condKernel x)) := by
          intro G hG hGI ab
          have hFg : Measurable (fun x => ∫ y, G (x,y) ∂μ.condKernel x) :=
            hG.stronglyMeasurable.integral_kernel_prod_right'.measurable
          have hm : ∀ N, Measurable
              (fun z : EuclideanSpace ℝ (Fin dx) × Ω =>
                (∑ i ∈ Finset.range N, κ z.1 (b N) (S i z.2).1 * G (S i z.2)) / (N * q z.1 N)) := by
            intro N
            apply Measurable.div
            · apply Finset.measurable_sum
              intro i _
              exact ((cm _ (aa N)).comp
                (measurable_fst.prodMk ((hS_meas i).comp measurable_snd).fst)).mul
                  (hG.comp ((hS_meas i).comp measurable_snd))
            · exact measurable_const.mul ((hqm N).comp measurable_fst)
          apply (Measure.ae_ae_comm ?_).mp (ef G hG hGI ab)
          simpa only [Pi.sub_apply, Function.comp_apply, tendsto_sub_nhds_zero_iff] using
            (measurableSet_tendsto (l := (atTop : Filter ℕ)) (𝓝 (0 : ℝ))
              (fun N => (hm N).sub (hFg.comp measurable_fst)))
        intro h hh dd
        let G := hh.aestronglyMeasurable.mk
          (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => h p.2)
        have hG : Measurable G := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        have heq : (fun p => h p.2) =ᵐ[μ] G := hh.aestronglyMeasurable.ae_eq_mk
        have hGI : Integrable G μ := hh.congr heq
        have ab : Integrable (fun p => |G p| * max (Real.log |G p|) 0) μ :=
          dd.congr (heq.mono fun p hp => congrArg
            (fun t : ℝ => |t| * max (Real.log |t|) 0) hp)
        have cq : ∀ᵐ ω ∂P, ∀ i, h (S i ω).2 = G (S i ω) := by
          rw [ae_all_iff]
          intro i
          have fe : ∀ᵐ p ∂(P.map (S i)), h p.2 = G p := by
            rw [hS_law i]
            exact heq
          exact ae_of_ae_map (hS_meas i).aemeasurable fe
        have au : ∀ᵐ x ∂μ.fst, (∫ y, h y ∂μ.condKernel x) = ∫ y, G (x,y) ∂μ.condKernel x := by
          have hh' : (fun p => h p.2) =ᵐ[μ.fst ⊗ₘ μ.condKernel] G := by
            rw [μ.disintegrate μ.condKernel]; exact heq
          filter_upwards [Measure.ae_ae_of_ae_compProd hh'] with x hx
          exact integral_congr_ae hx
        have ho := hraw G hG hGI ab
        have ee := hraw (fun _ => 1) measurable_const (integrable_const 1) (by simp)
        filter_upwards [ho, ee, cq] with ω hGω fy hEqω
        filter_upwards [hGω, fy, au, μ.fst.support_mem_ae] with x hxG ih hxEq hxS
        have hOne' : Tendsto
            (fun N => (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1) / (N * q x N)) atTop (𝓝 1) := by
          simpa using ih
        have eq := hxG.div hOne' (by norm_num : (1 : ℝ) ≠ 0)
        rw [div_one, ← hxEq] at eq
        apply eq.congr'
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hD : (N : ℝ) * q x N ≠ 0 := (mul_pos hNp (bu x hxS N)).ne'
        have hbN : b N = bandwidth C δ N := by dsimp [b]; rw [max_eq_left hN]
        have he : KNN.weightedMean
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N =
            (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1 * G (S i ω)) /
              (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1) := by
          unfold KNN.weightedMean
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          rw [kernelWeight, if_pos (Finset.mem_range.mp hi), hEqω i]
          dsimp [kernelScore, κ]
          rw [hbN]
          ring
        dsimp only [Pi.div_apply]
        rw [he]
        by_cases hz : (∑ i ∈ Finset.range N, κ x (b N) (S i ω).1) = 0
        · simp [hz]
        · field_simp [hD, hz, (bu x hxS N).ne', hNp.ne']
      obtain ⟨Dset, bc, dt, ci⟩ :=
        (TopologicalSpace.IsSeparable.of_separableSpace Z).exists_countable_dense_subset
      have hDc : Countable Dset := dt.to_subtype
      have hdis : μ.fst ⊗ₘ μ.condKernel = μ := μ.disintegrate μ.condKernel
      have hfst : μ.map Prod.fst = μ.fst := rfl
      have cj : ∀ᵐ x ∂(μ.map Prod.fst), x ∈ Xs ∧ ∀ᵐ y ∂(μ.condKernel x), y ∈ Ys := by
        have hμ : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.2 ∈ Ys ∧ p.1 ∈ Xs := by
          rw [hdis]; filter_upwards [hYs, hXs] with p h1 h2 using ⟨h1, h2⟩
        have h2 := Measure.ae_ae_of_ae_compProd hμ
        rw [hfst]
        filter_upwards [h2] with x hx
        refine ⟨?_, hx.mono fun y hy => hy.1⟩
        exact (hx.mono fun y hy => hy.2).exists.choose_spec
      have hint : ∀ᵐ x ∂(μ.map Prod.fst), ∀ z : Dset, Integrable (c z) (μ.condKernel x) := by
        rw [ae_all_iff]
        intro z
        rw [hfst]
        exact (h3.1 z (bc z.2)).condKernel_ae (f := fun p => c z p.2)
      have ey : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ z : Dset,
          Tendsto (fun N => KNN.weightedMean
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) (c z) N)
              atTop (𝓝 (KNN.condCost μ c z x)) := by
        have : ∀ z : Dset, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => KNN.weightedMean
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) (c z) N)
              atTop (𝓝 (KNN.condCost μ c z x)) := fun z =>
          av (c z) (h3.1 z (bc z.2)) (hmoment z (bc z.2))
        filter_upwards [ae_all_iff.2 this] with ω hω using ae_all_iff.2 hω
      have cy : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          Tendsto (fun N => KNN.weightedMean
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) (fun _ => 1) N)
              atTop (𝓝 1) := by
        have := av (fun _ => (1:ℝ)) (integrable_const _) (by simp)
        filter_upwards [this] with ω hω
        filter_upwards [hω] with x hx
        simpa using hx
      have ge : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ v : ℝ, ∃ R : ℝ,
          ∀ᶠ N in atTop, ∀ z ∈ Z, R ≤ ‖z‖ → v ≤ KNN.weightedCost c
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z := by
        rcases eh with hb | ⟨ex, hD⟩
        · obtain ⟨r, hr⟩ := hb.subset_closedBall 0
          refine ae_of_all _ fun ω => ae_of_all _ fun x v => ⟨r + 1, ?_⟩
          refine Eventually.of_forall fun N z hz hzr => ?_
          have := hr hz
          rw [Metric.mem_closedBall, dist_zero_right] at this
          linarith
        · obtain ⟨B, RB, hB⟩ := ex
          have hsep : ∀ R : ℕ, ∃ Dr ⊆ Z ∩ {z | (R:ℝ) ≤ ‖z‖}, Dr.Countable ∧
              Z ∩ {z | (R:ℝ) ≤ ‖z‖} ⊆ closure Dr :=
            fun R => (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
          choose Dr bh hDrc ct using hsep
          set E : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin dy)) :=
            fun M R => {y | ∀ d ∈ Dr R, (M:ℝ) ≤ c d y} with fx
          have hF1 : ∀ M R : ℕ, ∀ y ∈ Ys, y ∈ E M R → ∀ z ∈ Z, (R:ℝ) ≤ ‖z‖ → (M:ℝ) ≤ c z y := by
            intro M R y hy hyE z hz hzR
            obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (ct R ⟨hz, hzR⟩)
            have cz : Tendsto (fun n => c (u n) y) atTop (𝓝 (c z y)) := by
              rw [Metric.tendsto_atTop]
              intro ε hε
              obtain ⟨η, hη, hη'⟩ := h4 z hz (ε / 2) (by positivity)
              obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 hu η hη
              refine ⟨n0, fun n hn => ?_⟩
              have h1 := hn0 n hn
              have h2 := hη' (u n) (bh R (huD n)).1
                (by rw [← dist_eq_norm, dist_comm]; exact h1.le) y hy
              rw [Real.dist_eq, abs_sub_comm]
              linarith
            exact ge_of_tendsto cz (Eventually.of_forall fun n => hyE (u n) (huD n))
          have hF2 : ∀ M R : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin dx) ×
              EuclideanSpace ℝ (Fin dy) => (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2) μ := by
            intro M R
            have hnm : NullMeasurableSet (Prod.snd ⁻¹' E M R) μ := by
              have : Prod.snd ⁻¹' E M R = ⋂ d ∈ Dr R, {p : EuclideanSpace ℝ (Fin dx) ×
                  EuclideanSpace ℝ (Fin dy) | (M:ℝ) ≤ c d p.2} := by
                ext p; simp [fx]
              rw [this]
              refine NullMeasurableSet.biInter (hDrc R) fun d hd => ?_
              exact nullMeasurableSet_le aemeasurable_const
                (h3.1 d (bh R hd).1).aemeasurable
            have heq : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
                (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2) = (Prod.snd ⁻¹' E M R).indicator 1 := by
              ext p; simp [Set.indicator]
            rw [heq]
            refine Integrable.mono' (integrable_const (1:ℝ))
              (aestronglyMeasurable_const.indicator₀ hnm) (ae_of_all _ fun p => ?_)
            by_cases hp : p ∈ Prod.snd ⁻¹' E M R <;> simp [hp]
          have hF3 : ∀ M R : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin dx) ×
              EuclideanSpace ℝ (Fin dy) => |(E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2| *
                max (Real.log |(E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2|) 0) μ := by
            intro M R
            have : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
                |(E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2| *
                  max (Real.log |(E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2|) 0) = fun _ => 0 := by
              ext p
              by_cases hp : p.2 ∈ E M R <;> simp [hp]
            rw [this]; exact integrable_zero _ _ _
          have hcE : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ M R : ℕ,
              Tendsto (fun N => KNN.weightedMean
                (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                ((E M R).indicator 1) N)
                atTop (𝓝 (∫ y, (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x))) := by
            have : ∀ M R : ℕ, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
                Tendsto (fun N => KNN.weightedMean
                  (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                  ((E M R).indicator 1) N)
                  atTop (𝓝 (∫ y, (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x))) :=
              fun M R => av _ (hF2 M R) (hF3 M R)
            have h2 : ∀ᵐ ω ∂P, ∀ M R : ℕ, ∀ᵐ x ∂(μ.map Prod.fst),
                Tendsto (fun N => KNN.weightedMean
                  (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                  ((E M R).indicator 1) N)
                  atTop (𝓝 (∫ y, (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x))) := by
              rw [ae_all_iff]; intro M; rw [ae_all_iff]; exact this M
            filter_upwards [h2] with ω hω
            rw [ae_all_iff]; intro M; rw [ae_all_iff]; exact hω M
          have hIE : ∀ᵐ x ∂(μ.map Prod.fst), ∀ M R : ℕ,
              Integrable ((E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ)) (μ.condKernel x) := by
            rw [ae_all_iff]; intro M; rw [ae_all_iff]; intro R
            rw [hfst]
            exact (hF2 M R).condKernel_ae
          filter_upwards [ba, hcE] with ω hsω hcEω
          filter_upwards [hcEω, hIE, cj] with x hcx hIEx hYx v
          obtain ⟨D, hDYs, hDm, fw, ev⟩ := hD x hYx.1
          set q := (μ.condKernel x D).toReal with hq
          have bu : 0 < q := ENNReal.toReal_pos fw.ne' (measure_ne_top _ _)
          obtain ⟨M, hM⟩ := exists_nat_ge (|B| + 2 * (|v| + |B|) / q)
          have hMB : B ≤ (M:ℝ) := by
            have : 0 ≤ 2 * (|v| + |B|) / q := by positivity
            linarith [le_abs_self B]
          have hMq : |v| + |B| ≤ ((M:ℝ) - B) * (q / 2) := by
            have h1 : 2 * (|v| + |B|) / q ≤ (M:ℝ) - B := by linarith [le_abs_self B]
            have h2 : 2 * (|v| + |B|) / q * (q / 2) = |v| + |B| := by field_simp
            nlinarith
          obtain ⟨R1, hR1⟩ := ev M
          obtain ⟨R, hR⟩ := exists_nat_ge R1
          have hDE : D ⊆ E M R := fun y hy d hd =>
            hR1 d (bh R hd).1 (hR.trans (bh R hd).2) y hy
          have hp : q ≤ ∫ y, (E M R).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x) := by
            have hqi : ∫ y, D.indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x) = q := by
              rw [integral_indicator_one hDm]; rfl
            rw [← hqi]
            · apply integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (hIEx M R)
                (ae_of_all _ fun y => ?_)
              · by_cases hy : y ∈ D <;> simp [hy]
              · by_cases hy : y ∈ D
                · simp [hy, hDE hy]
                · simp only [Set.indicator_of_notMem hy]
                  by_cases hy' : y ∈ E M R <;> simp [hy']
          have hev : ∀ᶠ N in atTop, q / 2 ≤ KNN.weightedMean
                (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                ((E M R).indicator 1) N :=
            (hcx M R).eventually (le_mem_nhds (by linarith))
          refine ⟨max RB R, ?_⟩
          filter_upwards [hev] with N hN z hz hzR
          have hpt : ∀ i ∈ Finset.range N,
              kernelWeight K C δ (fun i => (S i ω).1) x N i *
                (B + ((M:ℝ) - B) * (E M R).indicator 1 (S i ω).2) ≤
              kernelWeight K C δ (fun i => (S i ω).1) x N i * c z (S i ω).2 := by
            intro i _
            apply mul_le_mul_of_nonneg_left _ (aj _ x N i)
            by_cases hyE : (S i ω).2 ∈ E M R
            · simp only [Set.indicator_of_mem hyE, Pi.one_apply, mul_one]
              have := hF1 M R _ (hsω i).1 hyE z hz ((le_max_right _ _).trans hzR)
              linarith
            · simp only [Set.indicator_of_notMem hyE, mul_zero, add_zero]
              exact hB z hz ((le_max_left _ _).trans hzR) _ (hsω i).1
          have hsum := Finset.sum_le_sum hpt
          have hexp : ∑ i ∈ Finset.range N, kernelWeight K C δ (fun i => (S i ω).1) x N i *
                (B + ((M:ℝ) - B) * (E M R).indicator 1 (S i ω).2) =
              B * ∑ i ∈ Finset.range N, kernelWeight K C δ (fun i => (S i ω).1) x N i +
              ((M:ℝ) - B) * KNN.weightedMean
                (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                ((E M R).indicator 1) N := by
            unfold KNN.weightedMean
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
          have hW0 : 0 ≤ ∑ i ∈ Finset.range N, kernelWeight K C δ (fun i => (S i ω).1) x N i :=
            Finset.sum_nonneg fun i _ => aj _ x N i
          have hW1 := an (fun i => (S i ω).1) x N
          have hBW : -|B| ≤ B * ∑ i ∈ Finset.range N,
              kernelWeight K C δ (fun i => (S i ω).1) x N i := by
            rcases le_total 0 B with hB0 | hB0
            · rw [abs_of_nonneg hB0]; nlinarith
            · rw [abs_of_nonpos hB0]; nlinarith
          have hMB' : 0 ≤ (M:ℝ) - B := by linarith
          have hmul : ((M:ℝ) - B) * (q / 2) ≤ ((M:ℝ) - B) * KNN.weightedMean
                (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
                ((E M R).indicator 1) N := mul_le_mul_of_nonneg_left hN hMB'
          unfold KNN.weightedCost KNN.weightedMean
          unfold KNN.weightedMean at hmul hexp
          beta_reduce at hmul hexp hsum ⊢
          linarith [le_abs_self v]
      have hdet : ∀ (w : ℕ → ℕ → ℝ) (ys : ℕ → EuclideanSpace ℝ (Fin dy))
          (x : EuclideanSpace ℝ (Fin dx)),
          (∀ N i, 0 ≤ w N i) → (∀ N, ∑ i ∈ Finset.range N, w N i ≤ 1) → (∀ i, ys i ∈ Ys) →
          (∀ᵐ y ∂(μ.condKernel x), y ∈ Ys) →
          (∀ z : Dset, Integrable (c z) (μ.condKernel x)) →
          (∀ z : Dset, Tendsto (fun N => KNN.weightedMean w ys (c z) N)
              atTop (𝓝 (KNN.condCost μ c z x))) →
          Tendsto (fun N => KNN.weightedMean w ys (fun _ => 1) N) atTop (𝓝 1) →
          (KNN.optSet μ c Z x).Nonempty →
          (∀ v : ℝ, ∃ R : ℝ,
            ∀ᶠ N in atTop, ∀ z ∈ Z, R ≤ ‖z‖ → v ≤ KNN.weightedCost c w ys N z) →
          (∀ᶠ N in atTop, (KNN.weightedArgmin c w ys Z N).Nonempty) ∧
          ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
            (∀ᶠ N in atTop, zN N ∈ KNN.weightedArgmin c w ys Z N) →
              (∀ zstar ∈ KNN.optSet μ c Z x,
                Tendsto (fun N => KNN.condCost μ c (zN N) x) atTop
                  (𝓝 (KNN.condCost μ c zstar x))) ∧
              Tendsto (fun N => Metric.infDist (zN N) (KNN.optSet μ c Z x))
                atTop (𝓝 0) := by
        intro w ys x hw0 hw1 hys hYx hIx hDx hOx hNx hCx
        have cb : ∀ z ∈ Z, ∀ ε > 0, ∃ η > 0, ∀ z' ∈ Z, ‖z - z'‖ ≤ η → ∀ N,
            |KNN.weightedCost c w ys N z -
              KNN.weightedCost c w ys N z'| ≤ ε := by
          intro z hz ε hε
          obtain ⟨η, hη, hη'⟩ := h4 z hz ε hε
          refine ⟨η, hη, fun z' hz' hzz' N => ?_⟩
          unfold KNN.weightedCost KNN.weightedMean
          rw [← Finset.sum_sub_distrib]
          calc |∑ i ∈ Finset.range N, (w N i * c z (ys i) - w N i * c z' (ys i))|
              ≤ ∑ i ∈ Finset.range N, |w N i * c z (ys i) - w N i * c z' (ys i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range N, w N i * ε := by
                apply Finset.sum_le_sum
                intro i _
                rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 N i)]
                exact mul_le_mul_of_nonneg_left (hη' z' hz' hzz' (ys i) (hys i)) (hw0 N i)
            _ = (∑ i ∈ Finset.range N, w N i) * ε := by rw [Finset.sum_mul]
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hw1 N) hε.le
            _ = ε := one_mul ε
        have hIZ : ∀ z ∈ Z, Integrable (c z) (μ.condKernel x) := by
          intro z hz
          obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (ci hz)
          have cz : ∀ y ∈ Ys, Tendsto (fun n => c (u n) y) atTop (𝓝 (c z y)) := by
            intro y hy
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨η, hη, hη'⟩ := h4 z hz (ε / 2) (by positivity)
            obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 hu η hη
            refine ⟨n0, fun n hn => ?_⟩
            have h1 := hn0 n hn
            have h2 := hη' (u n) (bc (huD n))
              (by rw [← dist_eq_norm, dist_comm]; exact h1.le) y hy
            rw [Real.dist_eq, abs_sub_comm]
            linarith
          have gt : AEStronglyMeasurable (c z) (μ.condKernel x) :=
            aestronglyMeasurable_of_tendsto_ae atTop
              (fun n => (hIx ⟨u n, huD n⟩).aestronglyMeasurable)
              (by filter_upwards [hYx] with y hy using cz y hy)
          obtain ⟨η, hη, hη'⟩ := h4 z hz 1 one_pos
          obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 hu η hη
          have hd : Integrable (c (u n0)) (μ.condKernel x) := hIx ⟨u n0, huD n0⟩
          refine Integrable.mono' (hd.norm.add (integrable_const 1)) gt ?_
          filter_upwards [hYx] with y hy
          have h2 := hη' (u n0) (bc (huD n0))
            (by rw [← dist_eq_norm, dist_comm]; exact (hn0 n0 le_rfl).le) y hy
          simp only [Pi.add_apply, Real.norm_eq_abs]
          linarith [abs_sub_abs_le_abs_sub (c z y) (c (u n0) y)]
        have db : ∀ z ∈ Z, ∀ ε > 0, ∃ η > 0, ∀ z' ∈ Z, ‖z - z'‖ ≤ η →
            |KNN.condCost μ c z x - KNN.condCost μ c z' x| ≤ ε := by
          intro z hz ε hε
          obtain ⟨η, hη, hη'⟩ := h4 z hz ε hε
          refine ⟨η, hη, fun z' hz' hzz' => ?_⟩
          unfold KNN.condCost
          rw [← integral_sub (hIZ z hz) (hIZ z' hz')]
          calc |∫ y, (c z y - c z' y) ∂(μ.condKernel x)|
              = ‖∫ y, (c z y - c z' y) ∂(μ.condKernel x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ε * (μ.condKernel x).real Set.univ := by
              apply norm_integral_le_of_norm_le_const
              filter_upwards [hYx] with y hy
              rw [Real.norm_eq_abs]; exact hη' z' hz' hzz' y hy
            _ = ε := by simp
        have hptZ : ∀ z ∈ Z, Tendsto (fun N => KNN.weightedCost c w ys N z)
            atTop (𝓝 (KNN.condCost μ c z x)) := by
          intro z hz
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨η1, hη1, hη1'⟩ := cb z hz (ε / 3) (by positivity)
          obtain ⟨η2, hη2, hη2'⟩ := db z hz (ε / 3) (by positivity)
          obtain ⟨d, hdD, hdz⟩ := Metric.mem_closure_iff.1 (ci hz) (min η1 η2)
            (lt_min hη1 hη2)
          have hdZ : d ∈ Z := bc hdD
          have hzd : ‖z - d‖ ≤ min η1 η2 := by rw [← dist_eq_norm]; exact hdz.le
          obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hDx ⟨d, hdD⟩) (ε / 3) (by positivity)
          refine ⟨N0, fun N hN => ?_⟩
          have e1 := hη1' d hdZ (hzd.trans (min_le_left _ _)) N
          have e2 := hη2' d hdZ (hzd.trans (min_le_right _ _))
          have e3 := hN0 N hN
          rw [Real.dist_eq] at e3 ⊢
          unfold KNN.weightedCost at e1 ⊢
          have := abs_sub_lt_iff.1 e3
          rw [abs_le] at e1 e2
          rw [abs_lt]
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, this.1, this.2]
        have ig : ∀ Kc ⊆ Z, IsCompact Kc → ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ Kc,
            |KNN.weightedCost c w ys N z - KNN.condCost μ c z x|
              ≤ ε := by
          intro Kc hKZ hKc ε hε
          have gb : ∀ z ∈ Z, ∃ η > 0, (∀ z' ∈ Z, ‖z - z'‖ ≤ η → ∀ N,
              |KNN.weightedCost c w ys N z -
                KNN.weightedCost c w ys N z'| ≤ ε / 3) ∧
              (∀ z' ∈ Z, ‖z - z'‖ ≤ η →
              |KNN.condCost μ c z x - KNN.condCost μ c z' x|
                ≤ ε / 3) := by
            intro z hz
            obtain ⟨η1, hη1, hη1'⟩ := cb z hz (ε / 3) (by positivity)
            obtain ⟨η2, hη2, hη2'⟩ := db z hz (ε / 3) (by positivity)
            exact ⟨min η1 η2, lt_min hη1 hη2,
              fun z' hz' h N => hη1' z' hz' (h.trans (min_le_left _ _)) N,
              fun z' hz' h => hη2' z' hz' (h.trans (min_le_right _ _))⟩
          choose! η ii hηN hηC using gb
          obtain ⟨t, htK, aw⟩ := hKc.elim_nhds_subcover (fun z => Metric.ball z (η z))
            (fun z hz => Metric.ball_mem_nhds z (ii z (hKZ hz)))
          have hev : ∀ᶠ N in atTop, ∀ s ∈ t,
              |KNN.weightedCost c w ys N s - KNN.condCost μ c s x|
                ≤ ε / 3 := by
            rw [Filter.eventually_all_finset]
            intro s hs
            have := (Metric.tendsto_atTop.1 (hptZ s (hKZ (htK s hs)))) (ε / 3) (by positivity)
            obtain ⟨N0, hN0⟩ := this
            filter_upwards [eventually_ge_atTop N0] with N hN
            exact (hN0 N hN).le
          filter_upwards [hev] with N hN z hz
          obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 (aw hz)
          have hsZ : s ∈ Z := hKZ (htK s hs)
          have hsz : ‖s - z‖ ≤ η s := by
            rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hzs).le
          have e1 := hηN s hsZ z (hKZ hz) hsz N
          have e2 := hηC s hsZ z (hKZ hz) hsz
          have e3 := hN s hs
          rw [abs_le] at e1 e2 e3 ⊢
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
        obtain ⟨zs, hzsZ, ce⟩ := hNx
        obtain ⟨R0, hR0N⟩ := hCx (KNN.condCost μ c zs x + 1)
        set R := max R0 (‖zs‖ + 1) with il
        have hKc : IsCompact (Z ∩ Metric.closedBall 0 R) :=
          (isCompact_closedBall 0 R).inter_left bn
        have hzsK : zs ∈ Z ∩ Metric.closedBall 0 R := by
          refine ⟨hzsZ, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans (by linarith) (le_max_right _ _)
        have hzsN : ∀ᶠ N in atTop, KNN.weightedCost c w ys N zs <
            KNN.condCost μ c zs x + 1 :=
          (hptZ zs hzsZ).eventually (gt_mem_nhds (by linarith))
        have hbig : ∀ᶠ N in atTop, ∀ z ∈ Z, R ≤ ‖z‖ →
            KNN.condCost μ c zs x + 1 ≤ KNN.weightedCost c w ys N z := by
          filter_upwards [hR0N] with N hN z hz hzR
          exact hN z hz ((le_max_left _ _).trans hzR)
        have gf : ∀ N, ContinuousOn (KNN.weightedCost c w ys N)
            (Z ∩ Metric.closedBall 0 R) := by
          intro N
          rw [Metric.continuousOn_iff]
          intro b hb ε hε
          obtain ⟨η, hη, hη'⟩ := cb b hb.1 (ε / 2) (by positivity)
          refine ⟨η, hη, fun a ha hab => ?_⟩
          have := hη' a ha.1 (by rw [← dist_eq_norm, dist_comm]; exact hab.le) N
          rw [Real.dist_eq, abs_sub_comm]
          linarith
        refine ⟨?_, ?_⟩
        · filter_upwards [hzsN, hbig] with N hN1 hN2
          obtain ⟨m, hmK, hmin⟩ := hKc.exists_isMinOn ⟨zs, hzsK⟩ (gf N)
          refine ⟨m, hmK.1, fun z' hz' => ?_⟩
          by_cases hz'R : ‖z'‖ ≤ R
          · exact hmin ⟨hz', by rw [Metric.mem_closedBall, dist_zero_right]; exact hz'R⟩
          · have h1 := hN2 z' hz' (le_of_not_ge hz'R)
            have h2 := hmin hzsK
            simp only [Set.mem_ofPred_eq] at h2
            linarith
        · intro zN hzN
          have hinK : ∀ᶠ N in atTop, zN N ∈ Z ∩ Metric.closedBall 0 R := by
            filter_upwards [hzN, hzsN, hbig] with N hN hN1 hN2
            refine ⟨hN.1, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hcon
            have h1 := hN2 (zN N) hN.1 (le_of_not_ge hcon)
            have h2 := hN.2 zs hzsZ
            linarith
          have bs : Tendsto (fun N => KNN.condCost μ c (zN N) x) atTop
              (𝓝 (KNN.condCost μ c zs x)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            have hu := ig _ Set.inter_subset_left hKc (ε / 3) (by positivity)
            have hp := (Metric.tendsto_atTop.1 (hptZ zs hzsZ)) (ε / 3) (by positivity)
            obtain ⟨N1, hN1⟩ := hp
            obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (hu.and (hinK.and hzN))
            refine ⟨max N1 N2, fun N hN => ?_⟩
            obtain ⟨hU, hK, hA⟩ := hN2 N (le_of_max_le_right hN)
            have e1 := hU (zN N) hK
            have e2 := hN1 N (le_of_max_le_left hN)
            have e3 := hA.2 zs hzsZ
            have e4 := ce (zN N) hA.1
            rw [Real.dist_eq] at e2 ⊢
            rw [abs_le] at e1
            rw [abs_lt] at e2 ⊢
            constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
          refine ⟨fun zstar dp => ?_, ?_⟩
          · have : KNN.condCost μ c zstar x = KNN.condCost μ c zs x :=
              le_antisymm (dp.2 zs hzsZ) (ce zstar dp.1)
            rw [this]; exact bs
          · by_contra hnot
            have gm : ∃ ε > 0, ∃ᶠ N in atTop,
                ε ≤ Metric.infDist (zN N) (KNN.optSet μ c Z x) := by
              by_contra hno
              push Not at hno
              apply hnot
              rw [Metric.tendsto_atTop]
              intro ε hε
              obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hno ε hε)
              refine ⟨N0, fun N hN => ?_⟩
              have := hN0 N hN
              rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
              linarith
            obtain ⟨ε, hε, hfr⟩ := gm
            obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop (hfr.and_eventually hinK)
            obtain ⟨a, haK, ψ, hψ, hlim⟩ := hKc.tendsto_subseq (fun k => (hφP k).2)
            have be : StrictMono (φ ∘ ψ) := hφ.comp hψ
            have hC1 : Tendsto (fun k => KNN.condCost μ c (zN ((φ ∘ ψ) k)) x)
                atTop (𝓝 (KNN.condCost μ c zs x)) :=
              bs.comp be.tendsto_atTop
            have hC2 : Tendsto (fun k => KNN.condCost μ c (zN ((φ ∘ ψ) k)) x)
                atTop (𝓝 (KNN.condCost μ c a x)) := by
              rw [Metric.tendsto_atTop]
              intro e he
              obtain ⟨η, hη, hη'⟩ := db a haK.1 (e / 2) (by positivity)
              obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.1 hlim η hη
              refine ⟨k0, fun k hk => ?_⟩
              have h1 := hk0 k hk
              have h2 := hη' (zN ((φ ∘ ψ) k)) (hφP (ψ k)).2.1
                (by rw [← dist_eq_norm, dist_comm]; exact h1.le)
              rw [Real.dist_eq, abs_sub_comm]
              simp only [Function.comp] at h2 ⊢
              linarith
            have hCa := tendsto_nhds_unique hC2 hC1
            have fz : a ∈ KNN.optSet μ c Z x :=
              ⟨haK.1, fun z' hz' => hCa ▸ ce z' hz'⟩
            obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.1 hlim ε hε
            have h1 := hk0 k0 le_rfl
            have h2 := (hφP (ψ k0)).1
            have h3 := Metric.infDist_le_dist_of_mem (x := zN (φ (ψ k0))) fz
            simp only [Function.comp] at h1
            linarith
      have hall : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (KNN.optSet μ c Z x).Nonempty ∧
          (∀ᶠ N in atTop, (prescription (.kernel K) C δ c Z S N ω x).Nonempty) ∧
          ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
            (∀ᶠ N in atTop, zN N ∈ prescription (.kernel K) C δ c Z S N ω x) →
              (∀ zstar ∈ KNN.optSet μ c Z x,
                Tendsto (fun N => KNN.condCost μ c (zN N) x) atTop
                  (𝓝 (KNN.condCost μ c zstar x))) ∧
              Tendsto (fun N => Metric.infDist (zN N) (KNN.optSet μ c Z x))
                atTop (𝓝 0) := by
        filter_upwards [ba, ey, cy, ge] with ω hsω hDω hOω hCω
        filter_upwards [hDω, hOω, hCω, cj, hint, h3.2] with x hDx hOx hCx hYx hIx hNx
        have := hdet (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) x
          (aj _ x) (an _ x) (fun i => (hsω i).1) hYx.2 hIx hDx hOx hNx hCx
        exact ⟨hNx, this.1, this.2⟩
      refine ⟨?_, ?_⟩
      · filter_upwards [hall] with ω hω
        filter_upwards [hω] with x hx
        exact ⟨hx.1, hx.2.1, fun zN hzN => (hx.2.2 zN hzN).1⟩
      · filter_upwards [hall] with ω hω
        filter_upwards [hω] with x hx
        exact ⟨hx.1, hx.2.1, fun zN hzN => (hx.2.2 zN hzN).2⟩
