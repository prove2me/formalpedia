-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:24.197564+00:00
-- url     : https://prove2.me/submissions/c415b20f-2f8f-43ec-b4d8-90877b7d18e7

import Mathlib
import Definitions.hex_27.hex_17.Def_LargeBSP_Homog_Supplement_PureBundle

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement
set_option maxHeartbeats 0

/-- Both sharp limits of Theorem 6, with the same pure-bundle optimum and actual sd.
The correction excludes only the sigma=0 degeneracy of the normalized claims. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0) (hν1 : Integrable id ν) (hν2 : MemLp id 2 ν)
    (hσ : 0 < sd ν) (hcramer : CramerCondition ν)
    (pstar : ℕ → ℝ) (hp : ∀ N, 0 < N → IsPureOptimum P X N (pstar N)) :
    Tendsto (fun N : ℕ => discount ν pstar N /
      (sd ν * Real.sqrt ((N : ℝ) * Real.log N))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ =>
      (PPD P X (fun _ => 0) N - pureRevenue P X N (pstar N)) /
      (sd ν * Real.sqrt ((N : ℝ) * Real.log N))) atTop (𝓝 1) := by
        (
        (
          set μ : ℝ := ∫ x, x ∂ν with hμdef
          set σ : ℝ := sd ν with hσdef
          set L : ℕ → ℝ := fun N => σ * Real.sqrt ((N : ℝ) * Real.log N) with hLdef
          set G : ℕ → ℝ → ℝ := fun N p => (P {ω | p ≤ V (fun i => X i ω) N N}).toReal with hGdef
          have hG0 : ∀ N p, 0 ≤ G N p := fun N p => ENNReal.toReal_nonneg
          have hG1 : ∀ N p, G N p ≤ 1 := fun N p => by
            simp only [hGdef]; exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
          have hGmono : ∀ N p p', p ≤ p' → G N p' ≤ G N p := fun N p p' h => by
            simp only [hGdef]
            exact ENNReal.toReal_mono (measure_ne_top _ _)
              (measure_mono (fun ω (hω : p' ≤ _) => (show p ≤ _ from le_trans h hω)))
          have hR : ∀ N p, pureRevenue P X N p = p * G N p := fun N p => rfl
          have hνnn : ∀ᵐ x ∂ν, 0 ≤ x := by
            rw [ae_iff]
            have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
            rw [this]; exact hν0
          have hμnn : 0 ≤ μ := integral_nonneg_of_ae hνnn
          have hμpos : 0 < μ := by
            rcases hμnn.lt_or_eq with h | h
            · exact h
            · exfalso
              have h0 : (fun x : ℝ => x) =ᵐ[ν] 0 :=
                (integral_eq_zero_iff_of_nonneg_ae hνnn hν1).1 h.symm
              have : sd ν = 0 := by
                simp only [sd]
                have : ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν = 0 := by
                  rw [← hμdef, ← h]
                  rw [integral_congr_ae (g := fun _ => (0:ℝ)) (h0.mono fun x hx => by simp at hx; simp [hx])]
                  simp
                rw [this]; simp
              linarith
          have hPPD : ∀ N, PPD P X (fun _ => 0) N = N * μ := by
            intro N
            simp only [PPD]
            have : ∀ n, ∫ ω, max (X n ω) 0 ∂P = μ := by
              intro n
              have h1 : ∫ ω, max (X n ω) 0 ∂P = ∫ x, max x 0 ∂(P.map (X n)) := by
                rw [integral_map (hXm n).aemeasurable (by fun_prop)]
              rw [h1, hXlaw n]
              exact integral_congr_ae (hνnn.mono fun x hx => by simp [hx])
            simp only [sub_zero, this]; simp
          have hLpos : ∀ᶠ N : ℕ in atTop, 0 < L N := by
            filter_upwards [eventually_ge_atTop 2] with N hN
            have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
            have : 0 < Real.log N := Real.log_pos (by linarith)
            exact mul_pos hσ (Real.sqrt_pos.2 (by positivity))
          have hLsmall : ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, L N ≤ c * (N * μ) := by
            intro c hc
            have hk : 0 < (c * μ / σ) ^ 2 := by positivity
            have hlog := (Real.isLittleO_log_id_atTop.bound hk)
            have hlog' := tendsto_natCast_atTop_atTop.eventually hlog
            filter_upwards [hlog', eventually_ge_atTop 1] with N hN hN1
            have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
            have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN1'
            simp only [Real.norm_eq_abs, id, abs_of_nonneg hl0, abs_of_nonneg (by linarith : (0:ℝ) ≤ N)] at hN
            have : Real.sqrt ((N : ℝ) * Real.log N) ≤ c * μ / σ * N := by
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith
            calc L N = σ * Real.sqrt ((N : ℝ) * Real.log N) := rfl
              _ ≤ σ * (c * μ / σ * N) := mul_le_mul_of_nonneg_left this hσ.le
              _ = c * (N * μ) := by field_simp
          have hV : ∀ N ω, V (fun i => X i ω) N N = ∑ i ∈ Finset.range N, X i ω := by
            intro N ω
            simp only [V, topSet]
            rw [Finset.filter_true_of_mem]
            intro i hi
            simp only [rank]
            calc _ ≤ ((Finset.range N).erase i).card := by
                  apply Finset.card_le_card
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_range] at hj
                  simp only [Finset.mem_erase, Finset.mem_range]
                  refine ⟨?_, hj.1⟩
                  rintro rfl
                  rcases hj.2 with h | h
                  · exact lt_irrefl _ h
                  · exact lt_irrefl _ h.2
              _ < N := by
                  rw [Finset.card_erase_of_mem hi, Finset.card_range]
                  have := Finset.mem_range.1 hi; omega
          have hmem : ∀ i, MemLp (X i) 2 P := by
            intro i
            have h := hν2
            rw [← hXlaw i] at h
            exact (memLp_map_measure_iff (by rw [hXlaw i]; exact measurable_id.aestronglyMeasurable)
              (hXm i).aemeasurable).1 h
          have hmeanX : ∀ i, ∫ ω, X i ω ∂P = μ := by
            intro i
            have : ∫ ω, X i ω ∂P = ∫ x, x ∂(P.map (X i)) := by
              rw [integral_map (hXm i).aemeasurable (by fun_prop)]
            rw [this, hXlaw i]
          have hvarX : ∀ i, variance (X i) P = σ ^ 2 := by
            intro i
            rw [← variance_id_map (hXm i).aemeasurable, hXlaw i,
              variance_eq_integral measurable_id.aemeasurable]
            simp only [hσdef, sd, id]
            rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
          have hσ0 : 0 < σ := hσ
          have hφ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s →
              Real.exp (-μ*s + (1-δ)*σ^2*s^2/2) ≤ ∫ x, Real.exp (-s*x) ∂ν ∧
              ∫ x, Real.exp (-s*x) ∂ν ≤ Real.exp (-μ*s + (1+δ)*σ^2*s^2/2) := by
            clear hp hG0 hG1 hGmono hR hPPD hLpos hLsmall hV hmem hmeanX hvarX hXi hXlaw hXm hν0
            have htay : ∀ u : ℝ, u ≤ 1 → |Real.exp u - 1 - u - u^2/2| ≤ 6 * |u|^3 := by
              intro u hu
              rcases le_or_gt (|u|) 1 with h | h
              · have := Real.exp_bound h (n := 3) (by norm_num)
                simp [Finset.sum_range_succ, Nat.factorial] at this
                have e : Real.exp u - 1 - u - u^2/2 = Real.exp u - (1 + u + u^2/2) := by ring
                rw [e]; norm_num at this
                calc _ ≤ |u| ^ 3 * (4 / 18) := by convert this using 2; ring
                  _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg u) 3]
              · have hu' : u < -1 := by
                  rcases lt_abs.1 h with h' | h'
                  · linarith
                  · linarith
                have hab : |u| = -u := abs_of_neg (by linarith)
                rw [hab]
                have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
                have h2 := Real.exp_pos u
                have h3 : 1 ≤ (-u) := by linarith
                have h3' : 1 ≤ (-u)^2 := by nlinarith
                have h4 : (-u) ≤ (-u)^3 := by nlinarith
                have h5 : (-u)^2 ≤ (-u)^3 := by nlinarith
                rw [abs_le]; constructor <;> nlinarith
            -- integrability
            obtain ⟨K, hK, hKf⟩ := hcramer
            have hexpint : ∀ t : ℝ, |t| < K → Integrable (fun x => Real.exp (t * x)) ν := by
              intro t ht
              refine ⟨by fun_prop, ?_⟩
              rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)]
              exact hKf t ht
            have hY3 : Integrable (fun x => |x - μ| ^ 3) ν := by
              have hp := hexpint (K/2) (by rw [abs_of_pos (by linarith)]; linarith)
              have hn := hexpint (-(K/2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
              have := integrable_pow_of_integrable_exp_mul (X := fun x : ℝ => x - μ) (t := K/2) (μ := ν)
                (by positivity) ?_ ?_ 3
              · have h2 := this.abs
                refine h2.congr (Eventually.of_forall fun x => ?_)
                simp [abs_pow]
              · refine (hp.const_mul (Real.exp (-(K/2) * μ))).congr (Eventually.of_forall fun x => ?_)
                simp only; rw [← Real.exp_add]; ring_nf
              · refine (hn.const_mul (Real.exp ((K/2) * μ))).congr (Eventually.of_forall fun x => ?_)
                simp only; rw [← Real.exp_add]; ring_nf
            intro δ hδ hδ1
            set C : ℝ := 6 * ∫ x, |x - μ| ^ 3 ∂ν with hC
            have hC0 : 0 ≤ C := by
              have := integral_nonneg (μ := ν) (f := fun x => |x - μ|^3) (fun x => by positivity); positivity
            have hσ2 : σ ^ 2 = ∫ x, (x - μ) ^ 2 ∂ν := by
              rw [hσdef, sd, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _), hμdef]
            have hY1 : ∫ x, (x - μ) ∂ν = 0 := by
              rw [integral_sub (f := fun x => x) hν1 (integrable_const _)]; simp [hμdef]
            have hY2i : Integrable (fun x => (x - μ) ^ 2) ν := by
              have := (hν2.sub (memLp_const μ)).integrable_sq
              simpa using this
            have hY1i : Integrable (fun x => x - μ) ν := hν1.sub (integrable_const _)
            -- main expansion
            have hexp : ∀ s, 0 ≤ s → s * μ ≤ 1 →
                |∫ x, Real.exp (-s*x) ∂ν - Real.exp (-μ*s) * (1 + σ^2*s^2/2)| ≤ Real.exp (-μ*s) * (C * s^3) := by
              intro s hs hsμ
              have hint : Integrable (fun x => Real.exp (-s*x)) ν := by
                refine Integrable.of_bound (by fun_prop) 1 (hνnn.mono fun x hx => ?_)
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_one_iff.2 (by nlinarith)
              have hpoly : Integrable (fun x => 1 + (-s*(x-μ)) + (-s*(x-μ))^2/2) ν := by
                refine ((integrable_const 1).add (hY1i.const_mul (-s))).add ?_
                refine (hY2i.const_mul (s^2/2)).congr (Eventually.of_forall fun x => ?_)
                simp only; ring
              have hpolyval : ∫ x, (1 + (-s*(x-μ)) + (-s*(x-μ))^2/2) ∂ν = 1 + σ^2*s^2/2 := by
                have e0 : (fun x => 1 + (-s*(x-μ)) + (-s*(x-μ))^2/2) =
                    fun x => (1 + (-s) * (x - μ)) + (s^2/2) * (x-μ)^2 := by ext x; ring
                rw [e0, integral_add (f := fun x => 1 + (-s) * (x - μ)) (g := fun x => (s^2/2) * (x-μ)^2)
                  ((integrable_const 1).add (hY1i.const_mul (-s))) (hY2i.const_mul (s^2/2)),
                  integral_add (f := fun _ => (1:ℝ)) (g := fun x => (-s) * (x - μ)) (integrable_const 1) (hY1i.const_mul (-s)),
                  integral_const_mul, integral_const_mul, hY1, ← hσ2]; simp; ring
              have hfac : ∀ x, Real.exp (-s*x) = Real.exp (-μ*s) * Real.exp (-s*(x-μ)) := by
                intro x; rw [← Real.exp_add]; ring_nf
              have e1 : ∫ x, Real.exp (-s*x) ∂ν - Real.exp (-μ*s) * (1 + σ^2*s^2/2)
                  = Real.exp (-μ*s) * ∫ x, (Real.exp (-s*(x-μ)) - (1 + (-s*(x-μ)) + (-s*(x-μ))^2/2)) ∂ν := by
                have hint2 : Integrable (fun x => Real.exp (-s*(x-μ))) ν :=
                  (hint.const_mul (Real.exp (μ*s))).congr (Eventually.of_forall fun x => by
                    simp only; rw [← Real.exp_add]; ring_nf)
                rw [integral_sub hint2 hpoly, hpolyval, mul_sub, ← integral_const_mul]
                congr 2; ext x; rw [hfac]
              rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              calc _ ≤ ∫ x, |Real.exp (-s*(x-μ)) - (1 + (-s*(x-μ)) + (-s*(x-μ))^2/2)| ∂ν :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ x, 6 * s^3 * |x - μ|^3 ∂ν := by
                    apply integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
                      (hY3.const_mul _)
                    filter_upwards [hνnn] with x hx
                    have := htay (-s*(x-μ)) (by nlinarith)
                    have e : Real.exp (-s*(x-μ)) - (1 + (-s*(x-μ)) + (-s*(x-μ))^2/2)
                      = Real.exp (-s*(x-μ)) - 1 - (-s*(x-μ)) - (-s*(x-μ))^2/2 := by ring
                    rw [e]; refine this.trans (le_of_eq ?_)
                    rw [abs_mul, abs_neg, abs_of_nonneg hs]; ring
                _ = C * s^3 := by rw [integral_const_mul, hC]; ring
            have hσ0 : 0 < σ := hσdef ▸ hσ
            filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1/(μ+1) by positivity),
              eventually_lt_nhds (show (0:ℝ) < δ*σ^2/(4*(C+1)) by positivity),
              eventually_lt_nhds (show (0:ℝ) < min 1 (δ/(σ^2+1)) by positivity)] with s h1 h2 h3 hs
            have hsμ : s * μ ≤ 1 := by
              rw [lt_div_iff₀ (by positivity)] at h1; nlinarith
            have hCs : C * s ≤ δ * σ^2 / 4 := by
              rw [lt_div_iff₀ (by positivity)] at h2; nlinarith [mul_nonneg hC0 hs]
            have hs1 : s < 1 := lt_of_lt_of_le h3 (min_le_left _ _)
            have hs2 : s < δ/(σ^2+1) := lt_of_lt_of_le h3 (min_le_right _ _)
            have hσs : σ^2 * s^2 ≤ δ := by
              rw [lt_div_iff₀ (by positivity)] at hs2
              have : s^2 ≤ s := by nlinarith
              nlinarith [sq_nonneg σ]
            have hE := hexp s hs hsμ
            have hE0 := Real.exp_pos (-μ*s)
            have hCs3 : C * s^3 ≤ δ * σ^2 * s^2 / 4 := by
              have : C * s^3 = (C*s) * s^2 := by ring
              rw [this]; nlinarith [sq_nonneg s]
            rw [abs_le] at hE
            constructor
            · set y := σ^2*s^2/2 with hy
              have hy0 : 0 ≤ y := by positivity
              have hz : |(1-δ)*y| ≤ 1 := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
              have hb := Real.abs_exp_sub_one_sub_id_le hz
              rw [abs_le] at hb
              have hz2 : ((1-δ)*y)^2 ≤ δ/2 * y := by
                have h1d : (1-δ)^2 ≤ 1 := by nlinarith
                have : ((1-δ)*y)^2 ≤ y^2 := by
                  rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right h1d (sq_nonneg y)
                have hy2 : y ≤ δ/2 := by rw [hy]; linarith
                have : y^2 ≤ δ/2 * y := by rw [sq]; exact mul_le_mul_of_nonneg_right hy2 hy0
                linarith
              have hexpz : Real.exp ((1-δ)*y) ≤ 1 + (1 - δ/2) * y := by linarith [hb.2]
              have hlow : Real.exp (-μ*s) * (C * s^3) ≤ Real.exp (-μ*s) * (δ/2 * y) := by
                apply mul_le_mul_of_nonneg_left _ hE0.le; rw [hy]; linarith
              calc Real.exp (-μ*s + (1-δ)*σ^2*s^2/2) = Real.exp (-μ*s) * Real.exp ((1-δ)*y) := by
                    rw [← Real.exp_add, hy]; ring_nf
                _ ≤ Real.exp (-μ*s) * (1 + (1 - δ/2) * y) := mul_le_mul_of_nonneg_left hexpz hE0.le
                _ = Real.exp (-μ*s) * (1 + y) - Real.exp (-μ*s) * (δ/2 * y) := by ring
                _ ≤ _ := by linarith [hE.1]
            · have h1y := Real.add_one_le_exp ((1+δ)*σ^2*s^2/2)
              calc _ ≤ Real.exp (-μ*s) * (1 + σ^2*s^2/2) + Real.exp (-μ*s) * (C * s^3) := by linarith
                _ ≤ Real.exp (-μ*s) * Real.exp ((1+δ)*σ^2*s^2/2) := by
                    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hE0.le
                    have : δ * σ^2 * s^2 / 4 ≤ δ * σ^2 * s^2 / 2 := by
                      have : 0 ≤ δ * σ^2 * s^2 := by positivity
                      linarith
                    linarith
                _ = _ := by rw [← Real.exp_add]
          set m : ℝ → ℝ := fun s => ∫ x, Real.exp (-s*x) ∂ν with hm
          set Sx : ℕ → Ω → ℝ := fun N ω => ∑ i ∈ Finset.range N, X i ω with hSdef
          have hSm : ∀ N, Measurable (Sx N) := fun N => by
            simp only [hSdef]; exact Finset.measurable_sum _ (fun i _ => hXm i)
          have hE : ∀ N s, ∫ ω, Real.exp (-s * Sx N ω) ∂P = m s ^ N := by
            intro N s
            have h := hXi.mgf_sum hXm (Finset.range N) (t := -s)
            have h1 : ∀ i, mgf (X i) P (-s) = m s := by
              intro i
              simp only [mgf, hm]
              rw [← hXlaw i, integral_map (hXm i).aemeasurable (by fun_prop)]
            simp only [h1, Finset.prod_const, Finset.card_range] at h
            rw [← h]; simp only [mgf, hSdef, Finset.sum_apply]
          have hXnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := by
            intro i
            rw [ae_iff]
            have : {ω | ¬ 0 ≤ X i ω} = X i ⁻¹' Set.Iio 0 := by ext ω; simp
            rw [this, ← Measure.map_apply (hXm i) measurableSet_Iio, hXlaw i, hν0]
          have hSnn : ∀ N, ∀ᵐ ω ∂P, 0 ≤ Sx N ω := by
            intro N
            filter_upwards [ae_all_iff.2 hXnn] with ω hω
            exact Finset.sum_nonneg fun i _ => hω i
          have hint : ∀ N s, 0 ≤ s → Integrable (fun ω => Real.exp (-s * Sx N ω)) P := by
            intro N s hs
            refine Integrable.of_bound (by have := hSm N; fun_prop) 1 ((hSnn N).mono fun ω hω => ?_)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.2 (by nlinarith)
          -- Chernoff
          have hcher : ∀ N s c, 0 ≤ s → P.real {ω | Sx N ω < c} ≤ Real.exp (s * c) * m s ^ N := by
            intro N s c hs
            have := measure_le_le_exp_mul_mgf (X := Sx N) (μ := P) c (t := -s) (by linarith)
              (by simpa using hint N s hs)
            refine le_trans (measureReal_mono (fun ω (h : Sx N ω < c) => (le_of_lt h : Sx N ω ≤ c))) ?_
            refine this.trans (le_of_eq ?_)
            rw [neg_neg]; congr 1
            rw [← hE N s]; simp only [mgf]
          -- window lower bound
          have hwin : ∀ N t t' t'' c a b, 0 ≤ t' → t' ≤ t → t ≤ t'' →
              m t ^ N ≤ Real.exp (-(t-t')*(c-a)) * m t' ^ N + Real.exp (-t*(c-b)) * P.real {ω | Sx N ω < c - a}
                + Real.exp ((t''-t)*(c-b)) * m t'' ^ N := by
            intro N t t' t'' c a b h1 h2 h3
            have ht0 : 0 ≤ t := by linarith
            have hmeas : MeasurableSet {ω | Sx N ω < c - a} := measurableSet_lt (hSm N) measurable_const
            have hi1 := (hint N t' h1).const_mul (Real.exp (-(t-t')*(c-a)))
            have hi2 : Integrable (Set.indicator {ω | Sx N ω < c - a} (fun _ => Real.exp (-t*(c-b)))) P :=
              (integrable_const _).indicator hmeas
            have hi3 := (hint N t'' (by linarith)).const_mul (Real.exp ((t''-t)*(c-b)))
            have hind : ∫ ω, Set.indicator {ω | Sx N ω < c - a} (fun _ => Real.exp (-t*(c-b))) ω ∂P
                = Real.exp (-t*(c-b)) * P.real {ω | Sx N ω < c - a} := by
              rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
            rw [← hE N t, ← hE N t', ← hE N t'', ← integral_const_mul, ← integral_const_mul, ← hind,
              ← integral_add hi1 hi2, ← integral_add (f := fun ω => Real.exp (-(t-t')*(c-a)) * Real.exp (-t' * Sx N ω) +
                Set.indicator {ω | Sx N ω < c - a} (fun _ => Real.exp (-t*(c-b))) ω)
                (g := fun ω => Real.exp ((t''-t)*(c-b)) * Real.exp (-t'' * Sx N ω)) (hi1.add hi2) hi3]
            apply integral_mono (hint N t ht0) ((hi1.add hi2).add hi3)
            intro ω
            rw [Pi.add_apply, Pi.add_apply]
            set x := Sx N ω
            have e1 := Real.exp_pos (-(t-t')*(c-a))
            have e2 := Real.exp_pos ((t''-t)*(c-b))
            have p1 : 0 ≤ Real.exp (-(t-t')*(c-a)) * Real.exp (-t' * x) := by positivity
            have p3 : 0 ≤ Real.exp ((t''-t)*(c-b)) * Real.exp (-t'' * x) := by positivity
            have p2 : 0 ≤ Set.indicator {ω | Sx N ω < c - a} (fun _ => Real.exp (-t*(c-b))) ω :=
              Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
            by_cases hA : c - a ≤ x
            · have : Real.exp (-t * x) ≤ Real.exp (-(t-t')*(c-a)) * Real.exp (-t' * x) := by
                rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
              linarith
            · push Not at hA
              by_cases hB : c - b ≤ x
              · have : Set.indicator {ω | Sx N ω < c - a} (fun _ => Real.exp (-t*(c-b))) ω = Real.exp (-t*(c-b)) := 
                  Set.indicator_of_mem (s := {ω | Sx N ω < c - a}) (show ω ∈ {ω | Sx N ω < c - a} from hA) _
                have : Real.exp (-t * x) ≤ Real.exp (-t*(c-b)) := Real.exp_le_exp.2 (by nlinarith)
                linarith
              · push Not at hB
                have : Real.exp (-t * x) ≤ Real.exp ((t''-t)*(c-b)) * Real.exp (-t'' * x) := by
                  rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
                linarith
          have hℓ : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          have hr : Tendsto (fun N : ℕ => Real.sqrt ((N:ℝ) * Real.log N) / N) atTop (𝓝 0) := by
            have h1 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
              have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
                (tendsto_natCast_atTop_atTop (R := ℝ))
              simpa [Function.comp_def] using this
            have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
            simp only [Real.sqrt_zero] at h2
            refine h2.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with N hN
            have hN' : (0:ℝ) < N := by exact_mod_cast hN
            simp only [Function.comp]
            have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
            rw [eq_div_iff hN'.ne', show Real.sqrt (Real.log N / N) * N = Real.sqrt (Real.log N / N) * Real.sqrt (N*N) by
              rw [Real.sqrt_mul_self hN'.le], ← Real.sqrt_mul (div_nonneg hl0 hN'.le)]
            congr 1; field_simp
          have hgen : ∀ N : ℕ, 2 ≤ N → ∀ k : ℝ, 0 < k →
              (k/σ * (Real.sqrt ((N:ℝ) * Real.log N) / N)) * (k * L N) = k^2 * Real.log N ∧
              N * σ^2 * (k/σ * (Real.sqrt ((N:ℝ) * Real.log N) / N))^2 = k^2 * Real.log N := by
            intro N hN k hk
            have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
            have hl : 0 < Real.log N := Real.log_pos (by linarith)
            have hw2 : Real.sqrt ((N:ℝ) * Real.log N) ^ 2 = N * Real.log N := Real.sq_sqrt (by positivity)
            rw [hLdef]; simp only
            constructor
            · have : k/σ * (Real.sqrt ((N:ℝ) * Real.log N) / N) * (k * (σ * Real.sqrt (N * Real.log N)))
                  = k^2 * Real.sqrt ((N:ℝ) * Real.log N) ^ 2 / N := by field_simp
              rw [this, hw2]; field_simp
            · have : N * σ^2 * (k/σ * (Real.sqrt ((N:ℝ) * Real.log N) / N))^2
                  = k^2 * Real.sqrt ((N:ℝ) * Real.log N) ^ 2 / N := by field_simp
              rw [this, hw2]; field_simp
          have hNexp : ∀ N : ℕ, 2 ≤ N → (N:ℝ) = Real.exp (Real.log N) := fun N hN =>
            (Real.exp_log (by have : (2:ℝ) ≤ N := (by exact_mod_cast hN); linarith)).symm
          have hLsq : ∀ N : ℕ, 2 ≤ N → L N ^ 2 = σ^2 * (N * Real.log N) := by
            intro N hN
            have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
            have hl : 0 < Real.log N := Real.log_pos (by linarith)
            rw [hLdef]; simp only; rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hLnn : ∀ N, 0 ≤ L N := fun N => by rw [hLdef]; positivity
          have hrk : ∀ k : ℝ, Tendsto (fun N : ℕ => k * (Real.sqrt ((N:ℝ) * Real.log N) / N)) atTop (𝓝 0) := by
            intro k; simpa using hr.const_mul k
          have hT1' : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              N * μ * P.real {ω | Sx N ω < N * μ - (1 + ε) * L N} ≤ ε * L N := by
            intro ε hε hε4
            have hs := (hrk ((1+ε)/σ)).eventually (hφ (ε/2) (by linarith) (by linarith))
            filter_upwards [hs, eventually_ge_atTop 2,
              hℓ.eventually (eventually_ge_atTop (μ^2/(ε^3*σ^2) + 1))] with N hφN hN hlN
            set ℓ := Real.log N with hℓdef
            set s := (1+ε)/σ * (Real.sqrt ((N:ℝ) * ℓ) / N) with hsdef
            have hs0 : 0 ≤ s := by positivity
            obtain ⟨hsa, hss⟩ := hgen N hN (1+ε) (by linarith)
            have hl1 : 1 ≤ ℓ := by
              have : 0 ≤ μ^2/(ε^3*σ^2) := by positivity
              linarith
            have hmu := (hφN hs0).2
            have hpow : m s ^ N ≤ Real.exp (N * (-μ*s + (1+ε/2)*σ^2*s^2/2)) := by
              rw [Real.exp_nat_mul]
              exact pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) hmu N
            have hP := hcher N s (N * μ - (1 + ε) * L N) hs0
            have hP2 : P.real {ω | Sx N ω < N * μ - (1 + ε) * L N} ≤ Real.exp (-(1+ε)*ℓ/2) := by
              refine hP.trans ?_
              refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_
              rw [← Real.exp_add]; apply Real.exp_le_exp.2
              have e : s * (N * μ - (1 + ε) * L N) + N * (-μ*s + (1+ε/2)*σ^2*s^2/2)
                  = -(s * ((1+ε) * L N)) + (1+ε/2)/2 * (N*σ^2*s^2) := by ring
              rw [e, hsa, hss]
              have hc : 0 ≤ ((1+ε)*ε*(1-ε)) * ℓ := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
              nlinarith [hc]
            have hq0 := Real.exp_pos (-(1+ε)*ℓ/2)
            have hPnn : 0 ≤ P.real {ω | Sx N ω < N * μ - (1 + ε) * L N} := measureReal_nonneg
            have hN0 : (0:ℝ) < N := by have : (2:ℝ) ≤ N := (by exact_mod_cast hN); linarith
            have key1 : N * μ * Real.exp (-(1+ε)*ℓ/2) ≤ ε * L N := by
              have hq2 : Real.exp (-(1+ε)*ℓ/2)^2 = Real.exp (-(1+ε)*ℓ) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              have hNe : (N:ℝ) * Real.exp (-(1+ε)*ℓ) = Real.exp (-ε*ℓ) := by
                rw [hNexp N hN, ← Real.exp_add, ← hℓdef]; congr 1; ring
              have hexp1 : μ^2 ≤ ε^2*σ^2*ℓ*Real.exp (ε*ℓ) := by
                have h1 := Real.add_one_le_exp (ε*ℓ)
                have h2 : μ^2 ≤ ε^3*σ^2*ℓ := by
                  have : μ^2/(ε^3*σ^2) ≤ ℓ := by linarith
                  rw [div_le_iff₀ (by positivity)] at this; linarith
                have h3 : ε^3*σ^2*ℓ ≤ ε^2*σ^2*ℓ*(ε*ℓ) := by
                  have : ε^2*σ^2*ℓ*(ε*ℓ) - ε^3*σ^2*ℓ = ε^3*σ^2*ℓ*(ℓ-1) := by ring
                  have : 0 ≤ ε^3*σ^2*ℓ*(ℓ-1) := mul_nonneg (by positivity) (by linarith)
                  linarith
                have h4 : ε^2*σ^2*ℓ*(ε*ℓ) ≤ ε^2*σ^2*ℓ*Real.exp (ε*ℓ) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                linarith
              have hexp2 : μ^2 * Real.exp (-ε*ℓ) ≤ ε^2*σ^2*ℓ := by
                have := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (-ε*ℓ)).le
                rw [mul_assoc (ε^2*σ^2*ℓ), ← Real.exp_add] at this
                simpa using this
              rw [← pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg hN0.le hμpos.le) hq0.le)
                (mul_nonneg hε.le (hLnn N)) two_ne_zero, mul_pow (ε), hLsq N hN,
                mul_pow, hq2]
              calc (N*μ)^2 * Real.exp (-(1+ε)*ℓ) = N * (μ^2 * (N * Real.exp (-(1+ε)*ℓ))) := by ring
                _ = N * (μ^2 * Real.exp (-ε*ℓ)) := by rw [hNe]
                _ ≤ N * (ε^2*σ^2*ℓ) := mul_le_mul_of_nonneg_left hexp2 hN0.le
                _ = _ := by ring
            calc _ ≤ N * μ * Real.exp (-(1+ε)*ℓ/2) := mul_le_mul_of_nonneg_left hP2 (by nlinarith)
              _ ≤ _ := key1
          have hT2' : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              10 * L N ≤ N * μ * P.real {ω | Sx N ω < N * μ - (1 - ε) * L N} := by
            intro ε hε hε4
            set η := ε/8 with hη
            set δ := η^2/8 with hδ
            have F1 : η + (1+δ)/2 - (1-δ)*(1+η)^2/2 ≤ -η^2/4 := by
              rw [hδ, hη]; nlinarith [mul_pos hε hε, pow_pos hε 3, pow_pos hε 4]
            have F2 : -η*(1+2*η) + (1+δ)*(1+2*η)^2/2 - (1-δ)*(1+η)^2/2 ≤ -η^2/4 := by
              rw [hδ, hη]; nlinarith [mul_pos hε hε, pow_pos hε 3, pow_pos hε 4]
            have F3 : -(1-ε)/2 ≤ (1-ε)^2*((1-δ)*(1+η)^2/2 - (1+η)*(1+2*η)) := by
              rw [hδ, hη]; nlinarith [mul_pos hε hε, pow_pos hε 3, pow_pos hε 4, pow_pos hε 5]
            have hη0 : 0 < η := by positivity
            have hδ0 : 0 < δ := by positivity
            have hδ1 : δ ≤ 1 := by rw [hδ, hη]; nlinarith
            have hs1 := (hrk ((1+η)*((1-ε)/σ))).eventually (hφ δ hδ0 hδ1)
            have hs0 := (hrk ((1-ε)/σ)).eventually (hφ δ hδ0 hδ1)
            have hs2 := (hrk ((1+2*η)*((1-ε)/σ))).eventually (hφ δ hδ0 hδ1)
            filter_upwards [hs0, hs1, hs2, eventually_ge_atTop 2,
              hℓ.eventually (eventually_ge_atTop (64/η^2 + 800*σ^2/(μ^2*ε^2) + 1))] with N hφ0 hφ1 hφ2 hN hlN
            set ℓ := Real.log N with hℓdef
            set s₀ := (1-ε)/σ * (Real.sqrt ((N:ℝ) * ℓ) / N) with hs₀def
            have hs₀ : 0 ≤ s₀ := by
              have : 0 < 1 - ε := by linarith
              positivity
            obtain ⟨hsa, hss⟩ := hgen N hN (1-ε) (by linarith)
            rw [← hs₀def] at hsa hss
            clear_value s₀
            set Q := (1-ε)^2 * ℓ with hQ
            have hl1 : 1 ≤ ℓ := by
              have : 0 ≤ 64/η^2 := by positivity
              have : 0 ≤ 800*σ^2/(μ^2*ε^2) := by positivity
              linarith
            have hQ0 : 0 ≤ Q := by positivity
            have hQ3 : 3 ≤ η^2 * Q / 4 := by
              have h1 : 64/η^2 ≤ ℓ := by
                have : 0 ≤ 800*σ^2/(μ^2*ε^2) := by positivity
                linarith
              rw [div_le_iff₀ (by positivity)] at h1
              have h3 : (3/4:ℝ) ≤ 1-ε := by linarith
              have h2 : (9/16:ℝ) ≤ (1-ε)^2 := by
                calc (9/16:ℝ) = (3/4)^2 := by norm_num
                  _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3 2
              have : (9/16) * (ℓ * η^2) ≤ (1-ε)^2 * (ℓ * η^2) := mul_le_mul_of_nonneg_right h2 (by positivity)
              have e : η^2*((1-ε)^2*ℓ) = (1-ε)^2*(ℓ*η^2) := by ring
              rw [hQ, e]; linarith
            have hQ4 : -η^2/4*Q ≤ -3 := by linarith
            obtain ⟨t, htdef⟩ : ∃ t, t = (1+η) * s₀ := ⟨_, rfl⟩
            obtain ⟨t'', ht''def⟩ : ∃ t'', t'' = (1+2*η) * s₀ := ⟨_, rfl⟩
            have ht : 0 ≤ t := by rw [htdef]; positivity
            have ht'' : 0 ≤ t'' := by rw [ht''def]; positivity
            have hφt := (hφ1 (by rw [mul_assoc, ← hs₀def, ← htdef]; exact ht)).1
            rw [mul_assoc, ← hs₀def, ← htdef] at hφt
            have hφs := (hφ0 hs₀).2
            have hφt'' := (hφ2 (by rw [mul_assoc, ← hs₀def, ← ht''def]; exact ht'')).2
            rw [mul_assoc, ← hs₀def, ← ht''def] at hφt''
            have hmn : ∀ u, 0 ≤ m u := fun u => integral_nonneg fun x => (Real.exp_pos _).le
            have hA : Real.exp (N * (-μ*t + (1-δ)*σ^2*t^2/2)) ≤ m t ^ N := by
              rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hφt N
            have hU0 : m s₀ ^ N ≤ Real.exp (N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2)) := by
              rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (hmn _) hφs N
            have hU2 : m t'' ^ N ≤ Real.exp (N * (-μ*t'' + (1+δ)*σ^2*t''^2/2)) := by
              rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (hmn _) hφt'' N
            obtain ⟨a, ha⟩ : ∃ a, a = (1-ε) * L N := ⟨_, rfl⟩
            obtain ⟨b, hb⟩ : ∃ b, b = (1+2*η) * a := ⟨_, rfl⟩
            obtain ⟨c, hc⟩ : ∃ c, c = (N:ℝ) * μ := ⟨_, rfl⟩
            have hst : s₀ ≤ t := by rw [htdef]; exact le_mul_of_one_le_left hs₀ (by linarith)
            have htt : t ≤ t'' := by rw [htdef, ht''def]; exact mul_le_mul_of_nonneg_right (by linarith) hs₀
            have hw := hwin N t s₀ t'' c a b hs₀ hst htt
            obtain ⟨EA, hEA⟩ : ∃ EA, EA = N * (-μ*t + (1-δ)*σ^2*t^2/2) := ⟨_, rfl⟩
            have hE1 : -(t-s₀)*(c-a) + N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2) ≤ EA - 3 := by
              have e : -(t-s₀)*(c-a) + N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2) - EA
                  = η * (s₀ * a) + (1+δ)/2 * (N*σ^2*s₀^2) - (1-δ)*(1+η)^2/2 * (N*σ^2*s₀^2) := by
                rw [hEA, htdef, hc]; ring
              have : -(t-s₀)*(c-a) + N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2) - EA ≤ -η^2/4 * Q := by
                rw [e, ha, hsa, hss]
                have := mul_le_mul_of_nonneg_right F1 hQ0
                linarith
              linarith [hQ4]
            have hE2 : (t''-t)*(c-b) + N * (-μ*t'' + (1+δ)*σ^2*t''^2/2) ≤ EA - 3 := by
              have e : (t''-t)*(c-b) + N * (-μ*t'' + (1+δ)*σ^2*t''^2/2) - EA
                  = -η*(1+2*η) * (s₀ * a) + (1+δ)*(1+2*η)^2/2 * (N*σ^2*s₀^2) - (1-δ)*(1+η)^2/2 * (N*σ^2*s₀^2) := by
                rw [hEA, htdef, ht''def, hc, hb]; ring
              have : (t''-t)*(c-b) + N * (-μ*t'' + (1+δ)*σ^2*t''^2/2) - EA ≤ -η^2/4 * Q := by
                rw [e, ha, hsa, hss]
                have := mul_le_mul_of_nonneg_right F2 hQ0
                linarith
              linarith [hQ4]
            have he3 : Real.exp (-3) ≤ 1/4 := by
              have := Real.add_one_le_exp 3
              rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            have hEAp := Real.exp_pos EA
            have hT1b : Real.exp (-(t-s₀)*(c-a)) * m s₀ ^ N ≤ Real.exp EA / 4 := by
              calc _ ≤ Real.exp (-(t-s₀)*(c-a)) * Real.exp (N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2)) :=
                    mul_le_mul_of_nonneg_left hU0 (Real.exp_pos _).le
                _ = Real.exp (-(t-s₀)*(c-a) + N * (-μ*s₀ + (1+δ)*σ^2*s₀^2/2)) := by rw [Real.exp_add]
                _ ≤ Real.exp (EA - 3) := Real.exp_le_exp.2 hE1
                _ = Real.exp EA * Real.exp (-3) := by rw [← Real.exp_add]; ring_nf
                _ ≤ Real.exp EA * (1/4) := mul_le_mul_of_nonneg_left he3 hEAp.le
                _ = _ := by ring
            have hT2b : Real.exp ((t''-t)*(c-b)) * m t'' ^ N ≤ Real.exp EA / 4 := by
              calc _ ≤ Real.exp ((t''-t)*(c-b)) * Real.exp (N * (-μ*t'' + (1+δ)*σ^2*t''^2/2)) :=
                    mul_le_mul_of_nonneg_left hU2 (Real.exp_pos _).le
                _ = Real.exp ((t''-t)*(c-b) + N * (-μ*t'' + (1+δ)*σ^2*t''^2/2)) := by rw [Real.exp_add]
                _ ≤ Real.exp (EA - 3) := Real.exp_le_exp.2 hE2
                _ = Real.exp EA * Real.exp (-3) := by rw [← Real.exp_add]; ring_nf
                _ ≤ Real.exp EA * (1/4) := mul_le_mul_of_nonneg_left he3 hEAp.le
                _ = _ := by ring
            set PR := P.real {ω | Sx N ω < c - a} with hPR
            have hA' : Real.exp EA ≤ m t ^ N := by rw [hEA]; exact hA
            have hmid : Real.exp EA / 2 ≤ Real.exp (-t*(c-b)) * PR := by linarith
            have hPlow : Real.exp (-(1-ε)*ℓ/2) / 2 ≤ PR := by
              have h1 : Real.exp (EA + t*(c-b)) / 2 ≤ PR := by
                have := mul_le_mul_of_nonneg_left hmid (Real.exp_pos (t*(c-b))).le
                rw [← mul_assoc, ← Real.exp_add] at this
                simp only [show t*(c-b) + -t*(c-b) = 0 by ring, Real.exp_zero, one_mul] at this
                rw [Real.exp_add]; linarith
              refine le_trans ?_ h1
              apply div_le_div_of_nonneg_right _ (by norm_num)
              apply Real.exp_le_exp.2
              have e : EA + t*(c-b) = (1-δ)*(1+η)^2/2 * (N*σ^2*s₀^2) - (1+η)*(1+2*η) * (s₀ * a) := by
                rw [hEA, htdef, hc, hb]; ring
              rw [e, ha, hsa, hss]
              have := mul_le_mul_of_nonneg_right F3 (show 0 ≤ ℓ by linarith)
              nlinarith
            have hPRe : P.real {ω | Sx N ω < N * μ - (1 - ε) * L N} = PR := by rw [hPR, hc, ha]
            rw [hPRe]
            have hN0 : (0:ℝ) < N := by have : (2:ℝ) ≤ N := (by exact_mod_cast hN); linarith
            have hq0 := Real.exp_pos (-(1-ε)*ℓ/2)
            have hq2 : Real.exp (-(1-ε)*ℓ/2)^2 = Real.exp (-(1-ε)*ℓ) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have hNe : (N:ℝ) * Real.exp (-(1-ε)*ℓ) = Real.exp (ε*ℓ) := by
              rw [hNexp N hN, ← Real.exp_add, ← hℓdef]; congr 1; ring
            have hexp1 : 400*σ^2*ℓ ≤ μ^2 * Real.exp (ε*ℓ) := by
              have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ε*ℓ by positivity)
              have h2 : 800*σ^2 ≤ μ^2*ε^2*ℓ := by
                have : 800*σ^2/(μ^2*ε^2) ≤ ℓ := by
                  have : 0 ≤ 64/η^2 := by positivity
                  linarith
                rw [div_le_iff₀ (by positivity)] at this; linarith
              have h3 : 400*σ^2*ℓ ≤ μ^2 * ((ε*ℓ)^2/2) := by
                have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ℓ by linarith)
                nlinarith
              have h4 : μ^2 * ((ε*ℓ)^2/2) ≤ μ^2 * Real.exp (ε*ℓ) :=
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ε*ℓ)]) (sq_nonneg μ)
              linarith
            have key2 : 10 * L N ≤ N * μ * (Real.exp (-(1-ε)*ℓ/2) / 2) := by
              rw [← pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (hLnn N))
                (mul_nonneg (mul_nonneg hN0.le hμpos.le) (by positivity)) two_ne_zero, mul_pow, hLsq N hN,
                mul_pow, div_pow, hq2]
              calc (10:ℝ)^2 * (σ^2 * (N*ℓ)) = N * (100*σ^2*ℓ) := by ring
                _ ≤ N * (μ^2 * Real.exp (ε*ℓ) / 4) := mul_le_mul_of_nonneg_left (by linarith) hN0.le
                _ = N * (μ^2 * (N * Real.exp (-(1-ε)*ℓ)) / 4) := by rw [hNe]
                _ = _ := by ring
            exact key2.trans (mul_le_mul_of_nonneg_left hPlow (mul_nonneg hN0.le hμpos.le))
          have hconv : ∀ N p, 1 - G N p = P.real {ω | Sx N ω < p} := by
            intro N p
            have hmeas : MeasurableSet {ω | p ≤ Sx N ω} := measurableSet_le measurable_const (hSm N)
            have : G N p = P.real {ω | p ≤ Sx N ω} := by
              simp only [hGdef, hV]; rfl
            rw [this, ← probReal_compl_eq_one_sub hmeas]
            congr 1; ext ω; simp [not_le]
          have hT1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              N * μ * (1 - G N (N * μ - (1 + ε) * L N)) ≤ ε * L N := by
            intro ε hε hε4
            filter_upwards [hT1' ε hε hε4] with N hN
            rw [hconv]; exact hN
          have hT2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              10 * L N ≤ N * μ * (1 - G N (N * μ - (1 - ε) * L N)) := by
            intro ε hε hε4
            filter_upwards [hT2' ε hε hε4] with N hN
            rw [hconv]; exact hN
          have hT3 : ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, N * μ + L N ≤ p → p * G N p ≤ N * μ / 2 := by
            have hlog4 : ∀ᶠ N : ℕ in atTop, 4 ≤ Real.log N :=
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
            have hbig : ∀ᶠ N : ℕ in atTop, 4 * σ ^ 2 ≤ μ ^ 2 * N := by
              have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
                (eventually_ge_atTop (4 * σ ^ 2 / μ ^ 2))
              filter_upwards [this] with N hN
              rw [div_le_iff₀ (by positivity)] at hN; linarith
            filter_upwards [hlog4, hbig, hLpos] with N hlog hb hL p hpL
            set t := p - N * μ with ht
            have htL : L N ≤ t := by linarith
            have htpos : 0 < t := by linarith
            -- Chebyshev
            set S : Ω → ℝ := ∑ i ∈ Finset.range N, X i with hS
            have hSmem : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hmem i)
            have hSmean : P[S] = N * μ := by
              have : P[S] = ∫ ω, ∑ i ∈ Finset.range N, X i ω ∂P := by
                congr 1; ext ω; simp [hS]
              rw [this, integral_finsetSum _ (fun i _ => (hmem i).integrable one_le_two)]
              simp [hmeanX]
            have hSvar : variance S P = N * σ ^ 2 := by
              rw [hS, IndepFun.variance_sum (fun i _ => hmem i)
                (fun i _ j _ hij => hXi.indepFun hij)]
              simp [hvarX]
            have hcheb := meas_ge_le_variance_div_sq hSmem htpos
            rw [hSmean, hSvar] at hcheb
            have hsub : {ω | p ≤ V (fun i => X i ω) N N} ⊆ {ω | t ≤ |S ω - N * μ|} := by
              intro ω hω
              simp only [Set.mem_setOf_eq, hV] at hω ⊢
              have : S ω = ∑ i ∈ Finset.range N, X i ω := by simp [hS]
              rw [this]
              exact le_trans (by linarith) (le_abs_self _)
            have hGle : G N p ≤ N * σ ^ 2 / t ^ 2 := by
              simp only [hGdef]
              apply ENNReal.toReal_le_of_le_ofReal (by positivity)
              exact le_trans (measure_mono hsub) hcheb
            have hg0 := hG0 N p
            have hgt : G N p * t ^ 2 ≤ N * σ ^ 2 := by
              rw [le_div_iff₀ (by positivity)] at hGle; exact hGle
            have hL2 : L N ^ 2 = σ ^ 2 * (N * Real.log N) := by
              simp only [hLdef]; rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hN0 : (0:ℝ) ≤ N := by positivity
            have hL2' : 4 * (N * σ ^ 2) ≤ L N ^ 2 := by rw [hL2]; nlinarith
            have ht2 : L N ^ 2 ≤ t ^ 2 := by nlinarith
            have hA : N * μ * G N p ≤ N * μ / 4 := by
              have : G N p * (4 * (N * σ ^ 2)) ≤ N * σ ^ 2 := by nlinarith
              rcases (show (0:ℝ) ≤ N * σ ^ 2 by positivity).lt_or_eq with h | h
              · have : G N p ≤ 1/4 := by nlinarith
                nlinarith
              · have hN : (N:ℝ) = 0 := by
                  rcases mul_eq_zero.1 h.symm with h' | h'
                  · exact h'
                  · exfalso; have := pow_pos hσ 2; linarith
                simp [hN]
            have hμL : 4 * σ ^ 2 ≤ μ * L N := by
              have h1 : (4 * σ ^ 2) ^ 2 ≤ (μ * L N) ^ 2 := by
                rw [mul_pow]; nlinarith [pow_pos hσ 2]
              exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
            have hB : t * G N p ≤ N * μ / 4 := by
              have htg : 0 ≤ t * G N p := by positivity
              have h1 : t * G N p * L N ≤ N * σ ^ 2 := by
                calc t * G N p * L N ≤ t * G N p * t := mul_le_mul_of_nonneg_left htL htg
                  _ = G N p * t ^ 2 := by ring
                  _ ≤ _ := hgt
              have h2 : t * G N p * (4 * σ ^ 2) ≤ (N * μ / 4) * (4 * σ ^ 2) := by
                calc t * G N p * (4 * σ ^ 2) ≤ t * G N p * (μ * L N) :=
                      mul_le_mul_of_nonneg_left hμL htg
                  _ = μ * (t * G N p * L N) := by ring
                  _ ≤ μ * (N * σ ^ 2) := mul_le_mul_of_nonneg_left h1 hμnn
                  _ = (N * μ / 4) * (4 * σ ^ 2) := by ring
              exact (mul_le_mul_iff_of_pos_right (show (0:ℝ) < 4 * σ ^ 2 by positivity)).1 h2
            have hpt : p = N * μ + t := by rw [ht]; ring
            have : p * G N p = N * μ * G N p + t * G N p := by linear_combination G N p * hpt
            linarith
          have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              (1 - ε) * L N ≤ discount ν pstar N ∧ discount ν pstar N ≤ (1 + 2 * ε) * L N ∧
              (1 - ε) * L N ≤ PPD P X (fun _ => 0) N - pureRevenue P X N (pstar N) ∧
              PPD P X (fun _ => 0) N - pureRevenue P X N (pstar N) ≤ (1 + 5 * ε) * L N := by
            intro ε hε hε4
            clear hV hmem hmeanX hvarX
            filter_upwards [hLpos, hLsmall (1/4) (by norm_num), hT1 ε hε hε4, hT2 ε hε hε4, hT3,
              eventually_gt_atTop 0] with N hL hLs h1 h2 h3 hN
            obtain ⟨hp0, hopt⟩ := hp N hN
            have hdisc : discount ν pstar N = N * μ - pstar N := rfl
            rw [hdisc, hPPD, hR]
            set p := pstar N
            set p₀ := (N : ℝ) * μ - (1 + ε) * L N
            set p₁ := (N : ℝ) * μ - (1 - ε) * L N
            have hNμ : 0 ≤ (N : ℝ) * μ := by positivity
            have hεL : ε * L N ≤ (1/4) * L N := mul_le_mul_of_nonneg_right hε4 hL.le
            have hεL0 : 0 ≤ ε * L N := mul_nonneg hε.le hL.le
            have hp₀def : p₀ = N * μ - (1 + ε) * L N := rfl
            have hp₁def : p₁ = N * μ - (1 - ε) * L N := rfl
            have hp₀ : 0 ≤ p₀ := by linarith
            have hR0 := hopt p₀ hp₀
            rw [hR, hR] at hR0
            have hGp₀ := hG1 N p₀
            have hGp₀' := hG0 N p₀
            have hlow0 : (N : ℝ) * μ - (1 + 2 * ε) * L N ≤ p₀ * G N p₀ := by
              have : p₀ * (1 - G N p₀) ≤ N * μ * (1 - G N p₀) :=
                mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              linarith
            have hGp := hG1 N p
            have hGp' := hG0 N p
            have hRp : p * G N p ≤ p := by
              have := mul_nonneg hp0 (sub_nonneg.2 hGp); linarith
            have hlower : (1 - ε) * L N ≤ N * μ - p := by
              by_contra hcon
              push Not at hcon
              have hpp₁ : p₁ < p := by linarith
              rcases le_or_gt (N * μ + L N) p with hbig | hsmall
              · have := h3 p hbig
                linarith
              · have hGle : G N p ≤ G N p₁ := hGmono N p₁ p hpp₁.le
                have hp₁half : (N : ℝ) * μ / 2 ≤ p₁ := by linarith
                have hGp₁ := hG1 N p₁
                have : p * G N p ≤ p * G N p₁ := mul_le_mul_of_nonneg_left hGle hp0
                have : (N : ℝ) * μ / 2 * (1 - G N p₁) ≤ p * (1 - G N p₁) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                linarith
            refine ⟨hlower, by linarith, ?_, ?_⟩
            · linarith
            · linarith
          have conv : ∀ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ᶠ N : ℕ in atTop,
              (1 - ε) * L N ≤ f N ∧ f N ≤ (1 + 5 * ε) * L N) →
              Tendsto (fun N => f N / L N) atTop (𝓝 1) := by
            intro f hf
            rw [tendsto_order]
            refine ⟨fun a ha => ?_, fun b hb => ?_⟩
            · have hε : 0 < min ((1 - a) / 2) (1/4) := lt_min (by linarith) (by norm_num)
              filter_upwards [hf _ hε (min_le_right _ _), hLpos] with N h hL
              rw [lt_div_iff₀ hL]
              have := mul_le_mul_of_nonneg_right (min_le_left ((1 - a) / 2) (1/4)) hL.le
              have := mul_pos (sub_pos.2 ha) hL
              linarith [h.1]
            · have hε : 0 < min ((b - 1) / 10) (1/4) := lt_min (by linarith) (by norm_num)
              filter_upwards [hf _ hε (min_le_right _ _), hLpos] with N h hL
              rw [div_lt_iff₀ hL]
              have := mul_le_mul_of_nonneg_right (min_le_left ((b - 1) / 10) (1/4)) hL.le
              have := mul_pos (sub_pos.2 hb) hL
              linarith [h.2]
          constructor
          · apply conv
            intro ε hε hε4
            filter_upwards [key ε hε hε4, hLpos] with N h hL
            exact ⟨h.1, by have := mul_nonneg hε.le hL.le; linarith [h.2.1]⟩
          · apply conv
            intro ε hε hε4
            filter_upwards [key ε hε hε4] with N h
            exact ⟨h.2.2.1, h.2.2.2⟩))
