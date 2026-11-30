-- Prove2me | solution 1 for EthierKurtz.ex_compactness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:54:02.365927+00:00
-- url     : https://prove2.me/submissions/bb7f77c7-843c-411e-99b2-9cbb2a509bbd

import Theorems.hex_ac.hex_67.Thm_LevyStochCalc_Brownian_Continuity_kolmogorovChentsov_modification
import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EX

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- fourth moments vs `eLpNorm` with exponent 4 -/
lemma eLpNorm_four_eq {P : Measure Ω} (f : Ω → EuclideanSpace ℝ (Fin d)) :
    eLpNorm f 4 P = (∫⁻ w, ‖f w‖ₑ ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1
  refine lintegral_congr fun w => ?_
  simp only [ENNReal.toReal_ofNat]
  exact_mod_cast ENNReal.rpow_natCast _ 4

lemma lintegral_four_eq {P : Measure Ω} (f : Ω → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ w, ‖f w‖ₑ ^ 4 ∂P = eLpNorm f 4 P ^ (4 : ℝ) := by
  rw [eLpNorm_four_eq, ← ENNReal.rpow_mul]; norm_num

/-- Minkowski: a fourth-moment bound at scales `≤ 1` propagates to all scales. -/
lemma moment_all_scales {P : Measure Ω} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ t, Measurable (X t)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s t : ℝ≥0, dist s t ≤ 1 →
      ∫⁻ w, ‖X t w - X s w‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * dist s t ^ 2))
    (s t : ℝ≥0) :
    ∫⁻ w, ‖X t w - X s w‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (K * (dist s t + 2) ^ 2 * dist s t ^ 2) := by
  wlog hst : s ≤ t generalizing s t
  · have h := this t s (le_of_not_ge hst)
    have e : ∀ w, ‖X s w - X t w‖ₑ = ‖X t w - X s w‖ₑ := fun w => by rw [← enorm_neg, neg_sub]
    simp_rw [e, dist_comm] at h; exact h
  set D : ℝ := dist s t with hD
  have hD0 : 0 ≤ D := dist_nonneg
  set m : ℕ := ⌈D⌉₊ + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hmD : D ≤ m := by have := Nat.le_ceil D; rw [hm]; push_cast; linarith
  have hm2 : (m : ℝ) ≤ D + 2 := by
    have := Nat.ceil_lt_add_one hD0; rw [hm]; push_cast; linarith
  have hdist : (t : ℝ) - s = D := by
    rw [hD, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by simpa using hst)]
  let τ : ℕ → ℝ≥0 := fun k => s + ((k : ℝ) * D / m).toNNReal
  have hτc : ∀ k, (τ k : ℝ) = s + k * D / m := fun k => by
    simp only [τ, NNReal.coe_add]; rw [Real.coe_toNNReal _ (by positivity)]
  have hτ0 : τ 0 = s := by ext; rw [hτc]; simp
  have hτm : τ m = t := by
    ext; rw [hτc]; field_simp; linarith
  have hτd : ∀ k, dist (τ k) (τ (k + 1)) = D / m := by
    intro k; rw [NNReal.dist_eq, hτc, hτc]; push_cast
    rw [show (s : ℝ) + k * D / m - (s + (k + 1) * D / m) = -(D / m) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have htel : (fun w => X t w - X s w) = fun w => ∑ k ∈ Finset.range m, (X (τ (k + 1)) w - X (τ k) w) := by
    funext w; rw [Finset.sum_range_sub (fun k => X (τ k) w), hτm, hτ0]
  have hpiece : ∀ k, eLpNorm (fun w => X (τ (k + 1)) w - X (τ k) w) 4 P ≤
      ENNReal.ofReal ((K * (D / m) ^ 2) ^ (1 / 4 : ℝ)) := by
    intro k
    rw [eLpNorm_four_eq]
    have h1 := hK (τ k) (τ (k + 1)) (by rw [hτd]; exact (div_le_one hm0).mpr hmD)
    rw [hτd] at h1
    calc (∫⁻ w, ‖X (τ (k + 1)) w - X (τ k) w‖ₑ ^ 4 ∂P) ^ (1 / 4 : ℝ)
        ≤ (ENNReal.ofReal (K * (D / m) ^ 2)) ^ (1 / 4 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = _ := ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
  have hsum : eLpNorm (fun w => X t w - X s w) 4 P ≤
      ENNReal.ofReal (m * (K * (D / m) ^ 2) ^ (1 / 4 : ℝ)) := by
    rw [htel]
    have hms : ∀ k ∈ Finset.range m, AEStronglyMeasurable
        (fun w => X (τ (k + 1)) w - X (τ k) w) P :=
      fun k _ => ((hXm _).sub (hXm _)).aestronglyMeasurable
    have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
    have hfun : (fun w => ∑ k ∈ Finset.range m, (X (τ (k + 1)) w - X (τ k) w)) =
        ∑ k ∈ Finset.range m, (fun w => X (τ (k + 1)) w - X (τ k) w) := by
      funext w; simp [Finset.sum_apply]
    rw [hfun]
    refine (eLpNorm_sum_le hms h4).trans ?_
    refine (Finset.sum_le_sum fun k _ => hpiece k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    simp
  rw [lintegral_four_eq]
  calc eLpNorm (fun w => X t w - X s w) 4 P ^ (4 : ℝ)
      ≤ (ENNReal.ofReal (m * (K * (D / m) ^ 2) ^ (1 / 4 : ℝ))) ^ (4 : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by norm_num)
    _ = ENNReal.ofReal (m ^ 2 * K * D ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
        rw [show (m : ℝ) ^ 4 * (K * (D / m) ^ 2) = m ^ 2 * K * D ^ 2 by field_simp]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : (m : ℝ) ^ 2 ≤ (D + 2) ^ 2 := pow_le_pow_left₀ hm0.le hm2 2
        nlinarith [mul_nonneg hK0 (sq_nonneg D)]


/-- Markov's inequality with fourth powers. -/
lemma meas_lt_norm_le {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {ρ : ℝ} (hρ : 0 < ρ) :
    P {w | ρ < ‖f w‖} ≤ (∫⁻ w, ‖f w‖ₑ ^ 4 ∂P) / ENNReal.ofReal (ρ ^ 4) := by
  have hne : ENNReal.ofReal (ρ ^ 4) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (hf.enorm.pow_const 4).aemeasurable hne ENNReal.ofReal_ne_top)
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.le hw.le 4)

/-- Lower semicontinuity of `∫⁻ ofReal g` under weak convergence, for continuous `g ≥ 0`. -/
lemma lintegral_le_of_tendsto {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {ν : ℕ → ProbabilityMeasure S} {ν' : ProbabilityMeasure S}
    (hν : Tendsto ν atTop (𝓝 ν')) (g : S → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (c : ℝ≥0∞) (hc : ∀ n, ∫⁻ x, ENNReal.ofReal (g x) ∂(ν n : Measure S) ≤ c) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure S) ≤ c := by
  by_cases hct : c = ∞
  · rw [hct]; exact le_top
  have hR : ∀ R : ℕ, ∫⁻ x, ENNReal.ofReal (min (g x) R) ∂(ν' : Measure S) ≤ c := by
    intro R
    let G : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (g x) R, hg.min continuous_const⟩ R (by
        intro x y
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := hg0 x; have h2 := hg0 y
        rw [abs_le]; constructor <;>
        · have := min_le_right (g x) R; have := min_le_right (g y) R
          have := le_min h1 (Nat.cast_nonneg (α := ℝ) R)
          have := le_min h2 (Nat.cast_nonneg (α := ℝ) R)
          linarith)
    have hG0 : ∀ x, 0 ≤ G x := fun x => le_min (hg0 x) (Nat.cast_nonneg R)
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) G
    have hbd : ∀ n, ∫ x, G x ∂(ν n : Measure S) ≤ c.toReal := by
      intro n
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0)
        G.continuous.aestronglyMeasurable]
      refine ENNReal.toReal_mono hct ((lintegral_mono fun x => ?_).trans (hc n))
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hle : ∫ x, G x ∂(ν' : Measure S) ≤ c.toReal := le_of_tendsto' hlim hbd
    have hint : Integrable G (ν' : Measure S) := G.integrable _
    have e : (fun x => ENNReal.ofReal (min (g x) R)) = fun x => ENNReal.ofReal (G x) := rfl
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hG0)]
    exact (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq (ENNReal.ofReal_toReal hct))
  have hmono : Monotone (fun (R : ℕ) (x : S) => ENNReal.ofReal (min (g x) R)) := by
    intro R R' h x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast h))
  have hsup : ∀ x, ENNReal.ofReal (g x) = ⨆ R : ℕ, ENNReal.ofReal (min (g x) R) := by
    intro x
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨R, hR⟩ := exists_nat_ge (g x)
    exact le_iSup_of_le R (le_of_eq (by rw [min_eq_left hR]))
  simp_rw [hsup]
  rw [lintegral_iSup (fun R => ((hg.min continuous_const).measurable).ennreal_ofReal) hmono]
  exact iSup_le hR


/-- comparing `E f(U)` and `E f(V)` for bounded Lipschitz `f` -/
lemma integral_lip_diff {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {k : ℕ} (f : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ) {C₀ : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C₀)
    {L : ℝ≥0} (hL : LipschitzWith L f)
    (U V : Ω' → Fin k → EuclideanSpace ℝ (Fin d)) (hU : Measurable U) (hV : Measurable V)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β)
    (hP : ∀ i, P {w | ρ < ‖U w i - V w i‖} ≤ ENNReal.ofReal β) :
    |∫ w, f (U w) ∂P - ∫ w, f (V w) ∂P| ≤ L * ρ + C₀ * (k * β) := by
  have hC0 : 0 ≤ C₀ := le_trans dist_nonneg (hC 0 0)
  have hfc : Continuous f := hL.continuous
  have hbdd : ∀ x, |f x| ≤ |f 0| + C₀ := by
    intro x
    have := hC x 0; rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (f x) (f 0); linarith
  have hint : ∀ W : Ω' → Fin k → EuclideanSpace ℝ (Fin d), Measurable W →
      Integrable (fun w => f (W w)) P := fun W hW =>
    Integrable.of_bound (hfc.measurable.comp hW).aestronglyMeasurable (|f 0| + C₀)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hbdd _)
  set bad : Set Ω' := ⋃ i, {w | ρ < ‖U w i - V w i‖}
  have hbadm : MeasurableSet bad := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (((measurable_pi_apply i).comp hU).sub
      ((measurable_pi_apply i).comp hV)).norm
  have hpt : ∀ w, |f (U w) - f (V w)| ≤ L * ρ + C₀ * bad.indicator 1 w := by
    intro w
    by_cases hw : w ∈ bad
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      have := hC (U w) (V w); rw [Real.dist_eq] at this
      have : 0 ≤ (L : ℝ) * ρ := by positivity
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero, add_zero]
      have hd : dist (U w) (V w) ≤ ρ := by
        refine (dist_pi_le_iff hρ.le).mpr fun i => ?_
        simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hw
        rw [dist_eq_norm]; exact hw i
      have := hL.dist_le_mul (U w) (V w); rw [Real.dist_eq] at this
      calc _ ≤ (L : ℝ) * dist (U w) (V w) := this
        _ ≤ _ := by gcongr
  rw [← integral_sub (hint U hU) (hint V hV)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi2 : Integrable (fun w => C₀ * bad.indicator (1 : Ω' → ℝ) w) P := by
    exact ((integrable_const (1 : ℝ)).indicator hbadm).const_mul C₀
  have hint2 : Integrable (fun w => (L : ℝ) * ρ + C₀ * bad.indicator 1 w) P :=
    (integrable_const _).add hi2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint2
    (ae_of_all _ hpt)).trans ?_
  have hval : ∫ w, ((L : ℝ) * ρ + C₀ * bad.indicator 1 w) ∂P = L * ρ + C₀ * P.real bad := by
    rw [integral_add (integrable_const _) hi2, integral_const, integral_const_mul,
      integral_indicator_one hbadm]
    simp
  rw [hval]
  have hbad : P.real bad ≤ k * β := by
    have h1 : P bad ≤ ∑ i : Fin k, P {w | ρ < ‖U w i - V w i‖} := measure_iUnion_fintype_le _ _
    have h2 : ∑ i : Fin k, P {w | ρ < ‖U w i - V w i‖} ≤ ∑ _i : Fin k, ENNReal.ofReal β :=
      Finset.sum_le_sum fun i _ => hP i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : P bad ≤ ENNReal.ofReal (k * β) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; exact h1.trans h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  nlinarith

/-- clamp a real time into `[0, N]` -/
noncomputable def clampN (N : ℝ≥0) (τ : ℝ) : ℝ≥0 := min τ.toNNReal N

lemma dist_clampN_le (N : ℝ≥0) (s t : ℝ) :
    |((clampN N s : ℝ≥0) : ℝ) - (clampN N t : ℝ≥0)| ≤ |s - t| := by
  unfold clampN
  have h1 : |((s.toNNReal : ℝ≥0) : ℝ) - (t.toNNReal : ℝ≥0)| ≤ |s - t| := by
    simp only [Real.coe_toNNReal']
    exact abs_max_sub_max_le_abs s t 0
  have h2 : |((min s.toNNReal N : ℝ≥0) : ℝ) - (min t.toNNReal N : ℝ≥0)| ≤
      |((s.toNNReal : ℝ≥0) : ℝ) - (t.toNNReal : ℝ≥0)| := by
    simp only [NNReal.coe_min]
    exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  exact h2.trans h1

lemma clampN_le (N : ℝ≥0) (τ : ℝ) : clampN N τ ≤ N := min_le_right _ _

lemma clampN_of_le {N t : ℝ≥0} (h : t ≤ N) : clampN N (t : ℝ) = t := by
  unfold clampN; rw [Real.toNNReal_coe, min_eq_left h]

/-- rational approximations from below -/
noncomputable def qseq (t : ℝ≥0) (n : ℕ) : ℚ≥0 := (⌊(t : ℝ) * (n + 1)⌋₊ : ℚ≥0) / (n + 1)

lemma qseq_coe (t : ℝ≥0) (n : ℕ) :
    (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) = (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) := by
  simp [qseq]

lemma qseq_le (t : ℝ≥0) (n : ℕ) : ((qseq t n : ℚ≥0) : ℝ≥0) ≤ t := by
  rw [← NNReal.coe_le_coe, qseq_coe, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma qseq_tendsto (t : ℝ≥0) :
    Tendsto (fun n => (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hlow : ∀ n : ℕ, (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) := by
    intro n
    rw [qseq_coe, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    have := Nat.lt_floor_add_one ((t : ℝ) * (n + 1))
    linarith
  have hup : ∀ n : ℕ, (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) ≤ t := fun n => by
    exact_mod_cast qseq_le t n
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (t : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow hup

lemma qseq_tendsto' (t : ℝ≥0) :
    Tendsto (fun n => ((qseq t n : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]; exact qseq_tendsto t


lemma euclid_eq_symm (x : EuclideanSpace ℝ (Fin d)) :
    x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i) := by
  ext i; simp

/-- enumeration of nonnegative rationals -/
noncomputable def qs (j : ℕ) : ℝ≥0 := (((Encodable.decode j : Option ℚ≥0).getD 0 : ℚ≥0) : ℝ≥0)

lemma qs_encode (q : ℚ≥0) : qs (Encodable.encode q) = (q : ℝ≥0) := by
  simp [qs, Encodable.encodek]

/-- rational approximation indices: `qs (κ t m)` is within `(1/16)^m` of `t`,
and equals `t` when `t` is rational -/
lemma exists_kappa : ∃ κ : ℝ≥0 → ℕ → ℕ, (∀ t m, dist (qs (κ t m)) t ≤ (1 / 16 : ℝ) ^ m) ∧
    ∀ (t : ℝ≥0) (m : ℕ) (q : ℚ≥0), (q : ℝ≥0) = t → κ t m = Encodable.encode q := by
  classical
  have : ∀ (t : ℝ≥0) (m : ℕ), ∃ j : ℕ, dist (qs j) t ≤ (1 / 16 : ℝ) ^ m ∧
      ∀ q : ℚ≥0, (q : ℝ≥0) = t → j = Encodable.encode q := by
    intro t m
    by_cases ht : ∃ q : ℚ≥0, (q : ℝ≥0) = t
    · obtain ⟨q, hq⟩ := ht
      refine ⟨Encodable.encode q, by rw [qs_encode, hq, dist_self]; positivity, fun q' hq' => ?_⟩
      have : q' = q := by
        have h2 : ((q' : ℝ≥0) : ℝ) = ((q : ℝ≥0) : ℝ) := by rw [hq, hq']
        exact_mod_cast h2
      rw [this]
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t : ℝ) < t + (1 / 16 : ℝ) ^ m by
        have : (0 : ℝ) < (1 / 16) ^ m := by positivity
        linarith)
      have hr0 : (0 : ℚ) ≤ r := by
        have : (0 : ℝ) ≤ r := le_trans t.2 hr1.le
        exact_mod_cast this
      refine ⟨Encodable.encode r.toNNRat, ?_, fun q hq => absurd ⟨q, hq⟩ ht⟩
      rw [qs_encode r.toNNRat, NNReal.dist_eq]
      have : ((r.toNNRat : ℝ≥0) : ℝ) = (r : ℝ) := by
        have h1 : ((r.toNNRat : ℚ) : ℝ) = (r : ℝ) := by rw [Rat.coe_toNNRat _ hr0]
        rw [← h1]; rfl
      rw [this, abs_of_nonneg (by linarith)]; linarith
  choose κ hκ1 hκ2 using this
  exact ⟨κ, hκ1, hκ2⟩

theorem compactness (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ n (s t : ℝ≥0), dist s t ≤ 1 →
      ∫⁻ w, ‖X n t w - X n s w‖ₑ ^ 4 ∂P n ≤ ENNReal.ofReal (K * dist s t ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧ (∀ w, Continuous (fun t => Y t w)) ∧
          (∀ s t : ℝ≥0, ∫⁻ w, ‖Y t w - Y s w‖ₑ ^ 4 ∂Q ≤
            ENNReal.ofReal (K * (dist s t + 2) ^ 2 * dist s t ^ 2)) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) := by
  classical
  have hXt : ∀ n t, Measurable (X n t) := fun n t => (hXm n).comp (measurable_const.prodMk measurable_id)
  -- all-scale moments
  set B : ℝ → ℝ := fun r => K * (r + 2) ^ 2 * r ^ 2 with hB
  have hmom : ∀ n (s t : ℝ≥0), ∫⁻ w, ‖X n t w - X n s w‖ₑ ^ 4 ∂P n ≤ ENNReal.ofReal (B (dist s t)) :=
    fun n s t => moment_all_scales (X n) (hXt n) hK0 (hK n) s t
  -- laws on the countable product
  let Φ : ∀ n, Ωs n → (ℕ → EuclideanSpace ℝ (Fin d)) := fun n w j => X n (qs j) w
  have hΦ : ∀ n, Measurable (Φ n) := fun n => measurable_pi_lambda _ fun j => hXt n _
  let νs : ℕ → ProbabilityMeasure (ℕ → EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨(P n).map (Φ n), Measure.isProbabilityMeasure_map (hΦ n).aemeasurable⟩
  -- tightness
  have htail : ∀ n (t : ℝ≥0) (R : ℝ), 0 < R → P n {w | R < ‖X n t w‖} ≤
      μ {x | R / 2 < ‖x‖} + ENNReal.ofReal (B t) / ENNReal.ofReal ((R / 2) ^ 4) := by
    intro n t R hR
    have hsub : {w | R < ‖X n t w‖} ⊆ (X n 0) ⁻¹' {x | R / 2 < ‖x‖} ∪
        {w | R / 2 < ‖X n t w - X n 0 w‖} := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage] at hw ⊢
      by_contra h; simp only [not_or, not_lt] at h
      have := norm_le_insert' (X n t w) (X n 0 w)
      have h3 : ‖X n t w‖ ≤ ‖X n 0 w‖ + ‖X n t w - X n 0 w‖ := by
        have := norm_add_le (X n 0 w) (X n t w - X n 0 w); simpa using this
      linarith [h.1, h.2]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [← Measure.map_apply (hXt n 0) (measurableSet_lt measurable_const measurable_norm), h0 n]
    · refine (meas_lt_norm_le ((hXt n t).sub (hXt n 0)) (by positivity)).trans ?_
      gcongr
      have e : dist (0 : ℝ≥0) t = t := by simp [NNReal.dist_eq]
      have := hmom n 0 t
      rwa [e] at this
  -- tail → 0
  have htail0 : ∀ (t : ℝ≥0) (η : ℝ≥0∞), 0 < η → ∃ R : ℝ, 0 < R ∧
      μ {x | R / 2 < ‖x‖} + ENNReal.ofReal (B t) / ENNReal.ofReal ((R / 2) ^ 4) ≤ η := by
    intro t η hη
    -- measure part
    have h1 : Tendsto (fun N : ℕ => μ {x : EuclideanSpace ℝ (Fin d) | (N : ℝ) < ‖x‖}) atTop (𝓝 0) := by
      have hanti : Antitone (fun N : ℕ => {x : EuclideanSpace ℝ (Fin d) | (N : ℝ) < ‖x‖}) := by
        intro N N' h x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact lt_of_le_of_lt (by exact_mod_cast h) hx
      have hinter : (⋂ N : ℕ, {x : EuclideanSpace ℝ (Fin d) | (N : ℝ) < ‖x‖}) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_lt]
        exact exists_nat_ge _
      have := tendsto_measure_iInter_atTop (μ := μ)
        (fun N => (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rwa [hinter, measure_empty] at this
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp h1) (η / 2) hη2
    -- moment part
    have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (B t) / ENNReal.ofReal ((N : ℝ) ^ 4))
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      by_cases hεt : ε = ∞
      · exact ⟨0, fun _ _ => by rw [hεt]; exact le_top⟩
      have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
      obtain ⟨N, hN⟩ := exists_nat_ge (B t / ε.toReal + 1)
      refine ⟨N, fun n hn => ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by
        have : (1 : ℝ) ≤ N := by
          have : 0 ≤ B t / ε.toReal := div_nonneg (by simp only [hB]; positivity) hε'.le
          linarith
        exact this.trans (by exact_mod_cast hn)
      have hBn : B t ≤ ε.toReal * (n : ℝ) ^ 4 := by
        have h3 : B t / ε.toReal ≤ n := by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
        have h4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
          calc (n : ℝ) = n ^ 1 := by ring
            _ ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        rw [div_le_iff₀ hε'] at h3
        nlinarith
      rw [ENNReal.div_le_iff (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
        ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (B t) ≤ ENNReal.ofReal (ε.toReal * (n : ℝ) ^ 4) :=
            ENNReal.ofReal_le_ofReal hBn
        _ = ε * ENNReal.ofReal ((n : ℝ) ^ 4) := by
            rw [ENNReal.ofReal_mul hε'.le, ENNReal.ofReal_toReal hεt]
    obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp h2) (η / 2) hη2
    refine ⟨2 * (max N₁ N₂ + 1 : ℕ), by positivity, ?_⟩
    have e : (2 * ((max N₁ N₂ + 1 : ℕ) : ℝ)) / 2 = ((max N₁ N₂ + 1 : ℕ) : ℝ) := by ring
    rw [e]
    calc _ ≤ η / 2 + η / 2 := add_le_add (hN₁ _ (by omega)) (hN₂ _ (by omega))
      _ = η := ENNReal.add_halves η
  -- tightness on the countable product
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ Kc : Set (ℕ → EuclideanSpace ℝ (Fin d)), IsCompact Kc ∧
      ∀ n, (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d))) Kcᶜ ≤ ε := by
    intro ε hε
    have hηpos : ∀ j : ℕ, 0 < ε / 2 * 2⁻¹ ^ j := fun j =>
      ENNReal.mul_pos (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
        (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) j).ne'
    choose R hR0 hR using fun j => htail0 (qs j) (ε / 2 * 2⁻¹ ^ j) (hηpos j)
    refine ⟨Set.pi Set.univ (fun j => Metric.closedBall 0 (R j)),
      isCompact_univ_pi fun j => isCompact_closedBall _ _, fun n => ?_⟩
    have hsub : (Set.pi Set.univ (fun j => Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R j)))ᶜ
        ⊆ ⋃ j, {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right, not_forall, not_le] at hω
      simpa using hω
    calc (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d))) _
        ≤ (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
            (⋃ j, {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖}) := measure_mono hsub
      _ ≤ ∑' j, (νs n : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
            {ω : ℕ → EuclideanSpace ℝ (Fin d) | R j < ‖ω j‖} := measure_iUnion_le _
      _ ≤ ∑' j, ε / 2 * 2⁻¹ ^ j := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          change (P n).map (Φ n) _ ≤ _
          rw [Measure.map_apply (hΦ n) (measurableSet_lt measurable_const
            ((measurable_pi_apply j).norm))]
          exact (htail n (qs j) (R j) (hR0 j)).trans (hR j)
      _ = ε := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
            ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hT : IsTightMeasureSet {((ρ : ProbabilityMeasure (ℕ → EuclideanSpace ℝ (Fin d))) :
      Measure (ℕ → EuclideanSpace ℝ (Fin d))) | ρ ∈ Set.range νs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨Kc, hKc, h⟩ := htight ε hε
    refine ⟨Kc, hKc, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact h n
  obtain ⟨νL, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
      (fun n => subset_closure ⟨n, rfl⟩)
  set Q : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := (νL : Measure (ℕ → EuclideanSpace ℝ (Fin d)))
    with hQ
  have hlimφ : Tendsto (fun n => νs (φ n)) atTop (𝓝 νL) := hlim
  have hB0 : ∀ r, 0 ≤ r → 0 ≤ B r := fun r hr => by simp only [hB]; positivity
  have hBmono : ∀ r r', 0 ≤ r → r ≤ r' → B r ≤ B r' := by
    intro r r' hr hrr
    simp only [hB]
    have h1 : (r + 2) ^ 2 ≤ (r' + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : r ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hr hrr 2
    have h3 : 0 ≤ (r + 2) ^ 2 := by positivity
    calc K * (r + 2) ^ 2 * r ^ 2 ≤ K * (r' + 2) ^ 2 * r ^ 2 := by gcongr
      _ ≤ K * (r' + 2) ^ 2 * r' ^ 2 := by gcongr
  have hBcont : Continuous B := by simp only [hB]; fun_prop
  -- (1) coordinate moments of the limit
  have hcoord : ∀ i j : ℕ, ∫⁻ ω, ‖ω j - ω i‖ₑ ^ 4 ∂Q ≤ ENNReal.ofReal (B (dist (qs i) (qs j))) := by
    intro i j
    have e : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ₑ ^ 4 = ENNReal.ofReal (‖x‖ ^ 4) := fun x => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [e]
    refine lintegral_le_of_tendsto hlimφ (fun ω => ‖ω j - ω i‖ ^ 4)
      (((continuous_apply j).sub (continuous_apply i)).norm.pow 4) (fun _ => by positivity) _
      (fun n => ?_)
    change ∫⁻ x, ENNReal.ofReal (‖x j - x i‖ ^ 4) ∂(P (φ n)).map (Φ (φ n)) ≤ _
    have hgm : Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (‖x j - x i‖ ^ 4)) :=
      (((measurable_pi_apply j).sub (measurable_pi_apply i)).norm.pow_const 4).ennreal_ofReal
    rw [lintegral_map hgm (hΦ _)]
    simp_rw [← e]
    exact hmom (φ n) (qs i) (qs j)
  -- (2) rational approximations
  obtain ⟨κ, hκ, hκq⟩ := exists_kappa
  have hκt : ∀ t, Tendsto (fun m => qs (κ t m)) atTop (𝓝 t) := by
    intro t
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (hκ t) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- (3) a.s. convergence along the approximations
  have hconv : ∀ t, ∀ᵐ ω ∂Q, ∃ c, Tendsto (fun m => ω (κ t m)) atTop (𝓝 c) := by
    intro t
    set sm : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin d)) := fun m =>
      {ω | (1 / 2 : ℝ) ^ m < ‖ω (κ t (m + 1)) - ω (κ t m)‖}
    have hsm : ∀ m, Q (sm m) ≤ ENNReal.ofReal (64 * K * (1 / 16 : ℝ) ^ m) := by
      intro m
      have hδ : dist (qs (κ t m)) (qs (κ t (m + 1))) ≤ 2 * (1 / 16 : ℝ) ^ m := by
        calc _ ≤ dist (qs (κ t m)) t + dist t (qs (κ t (m + 1))) := dist_triangle _ _ _
          _ ≤ (1 / 16 : ℝ) ^ m + (1 / 16 : ℝ) ^ (m + 1) := by
              rw [dist_comm t]; exact add_le_add (hκ t m) (hκ t (m + 1))
          _ ≤ 2 * (1 / 16 : ℝ) ^ m := by
              have : (1 / 16 : ℝ) ^ (m + 1) ≤ (1 / 16) ^ m :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
      have hδ1 : 2 * (1 / 16 : ℝ) ^ m ≤ 2 := by
        have : (1 / 16 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hmeas : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) =>
          ω (κ t (m + 1)) - ω (κ t m)) :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      refine (meas_lt_norm_le (ρ := (1 / 2 : ℝ) ^ m) hmeas (by positivity)).trans ?_
      refine (ENNReal.div_le_div_right ((hcoord _ _).trans
        (ENNReal.ofReal_le_ofReal (hBmono _ _ dist_nonneg hδ))) _).trans ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ m) ^ 4 := by positivity
      rw [div_le_iff₀ hpos]
      simp only [hB]
      have e1 : ((1 / 2 : ℝ) ^ m) ^ 4 = (1 / 16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e1]
      have hx0 : 0 ≤ (1 / 16 : ℝ) ^ m := by positivity
      have hx1 : (1 / 16 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : K * (2 * (1 / 16 : ℝ) ^ m + 2) ^ 2 * (2 * (1 / 16 : ℝ) ^ m) ^ 2 ≤
          64 * K * (1 / 16 : ℝ) ^ m * (1 / 16 : ℝ) ^ m := by
        have h4 : (2 * (1 / 16 : ℝ) ^ m + 2) ^ 2 ≤ 16 := by nlinarith
        calc K * (2 * (1 / 16 : ℝ) ^ m + 2) ^ 2 * (2 * (1 / 16 : ℝ) ^ m) ^ 2
            ≤ K * 16 * (2 * (1 / 16 : ℝ) ^ m) ^ 2 := by gcongr
          _ = 64 * K * (1 / 16 : ℝ) ^ m * (1 / 16 : ℝ) ^ m := by ring
      linarith
    have hsum : ∑' m, Q (sm m) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsm)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have hcs : CauchySeq (fun m => ω (κ t (m + N))) := by
      refine cauchySeq_of_le_geometric_two (C := 2 * (1 / 2 : ℝ) ^ N) fun m => ?_
      have := hN (m + N) (by omega)
      simp only [sm, Set.mem_ofPred_eq, not_lt] at this
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      calc _ ≤ (1 / 2 : ℝ) ^ (m + N) := by
            have e : m + 1 + N = m + N + 1 := by ring
            rw [e]; exact this
        _ = 2 * (1 / 2 : ℝ) ^ N / 2 / 2 ^ m := by
            rw [pow_add]; field_simp
            rw [← mul_pow]; norm_num
    exact cauchySeq_tendsto_of_complete ((cauchySeq_shift N).mp hcs)
  -- (4) the limit process at real times
  set A : ℝ≥0 → Set (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun t => {ω | ∃ c, Tendsto (fun m => ω (κ t m)) atTop (𝓝 c)} with hA
  have hAm : ∀ t, MeasurableSet (A t) := fun t =>
    StronglyMeasurable.measurableSet_exists_tendsto
      (fun m => (continuous_apply (κ t m)).stronglyMeasurable)
  set Xh : ℝ≥0 → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω => if ω ∈ A t then limUnder atTop (fun m => ω (κ t m)) else 0 with hXh
  have hXh_tend : ∀ t ω, ω ∈ A t → Tendsto (fun m => ω (κ t m)) atTop (𝓝 (Xh t ω)) := by
    intro t ω hω
    simp only [hXh, if_pos hω]
    exact tendsto_nhds_limUnder hω
  have hXhm : ∀ t, Measurable (Xh t) := by
    intro t
    refine measurable_of_tendsto_metrizable' atTop (f := fun m ω =>
      if ω ∈ A t then ω (κ t m) else 0) (fun m => ?_) ?_
    · exact Measurable.ite (hAm t) (measurable_pi_apply _) measurable_const
    · rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ A t
      · simp only [if_pos hω]; exact hXh_tend t ω hω
      · simp only [if_neg hω, hXh]; exact tendsto_const_nhds
  have hXhq : ∀ (q : ℚ≥0) ω, Xh (q : ℝ≥0) ω = ω (Encodable.encode q) := by
    intro q ω
    have hk : ∀ m, κ (q : ℝ≥0) m = Encodable.encode q := fun m => hκq _ m q rfl
    have hmem : ω ∈ A (q : ℝ≥0) := ⟨ω (Encodable.encode q), by simp only [hk]; exact tendsto_const_nhds⟩
    have := hXh_tend _ ω hmem
    simp only [hk] at this
    exact (tendsto_nhds_unique this tendsto_const_nhds)
  -- (5) moments of the limit process
  have hXhmom : ∀ s t : ℝ≥0, ∫⁻ ω, ‖Xh t ω - Xh s ω‖ₑ ^ 4 ∂Q ≤ ENNReal.ofReal (B (dist s t)) := by
    intro s t
    have hae : ∀ᵐ ω ∂Q, Tendsto (fun m => ‖ω (κ t m) - ω (κ s m)‖ₑ ^ 4) atTop
        (𝓝 (‖Xh t ω - Xh s ω‖ₑ ^ 4)) := by
      filter_upwards [hconv t, hconv s] with ω ht hs
      exact (ENNReal.continuous_pow 4).continuousAt.tendsto.comp
        (continuous_enorm.continuousAt.tendsto.comp
          ((hXh_tend t ω ht).sub (hXh_tend s ω hs)))
    calc ∫⁻ ω, ‖Xh t ω - Xh s ω‖ₑ ^ 4 ∂Q
        = ∫⁻ ω, liminf (fun m => ‖ω (κ t m) - ω (κ s m)‖ₑ ^ 4) atTop ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω using hω.liminf_eq.symm
      _ ≤ liminf (fun m => ∫⁻ ω, ‖ω (κ t m) - ω (κ s m)‖ₑ ^ 4 ∂Q) atTop := by
          refine lintegral_liminf_le' fun m => ?_
          have h1 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => ω (κ t m) - ω (κ s m)) :=
            (measurable_pi_apply (κ t m)).sub (measurable_pi_apply (κ s m))
          exact (h1.enorm.pow_const 4).aemeasurable
      _ ≤ liminf (fun m => ENNReal.ofReal (B (dist (qs (κ s m)) (qs (κ t m))))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun m => hcoord _ _)
      _ = ENNReal.ofReal (B (dist s t)) := by
          refine Tendsto.liminf_eq ?_
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            ((hBcont.tendsto _).comp ((hκt s).dist (hκt t)))
  -- (6) Kolmogorov–Chentsov, coordinatewise, on `[0, N]`
  have hcoordm : ∀ (i : Fin d), Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  have hkc : ∀ (N : ℕ) (i : Fin d), ∃ Yc : ℝ → (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ᵐ ω ∂Q, Continuous (fun τ => Yc τ ω)) ∧
        ∀ τ : ℝ, ∀ᵐ ω ∂Q, Yc τ ω = Xh (clampN N τ) ω i := by
    intro N i
    let Z : ℝ → (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun τ ω => Xh (clampN N τ) ω i
    have hZm : ∀ τ, Measurable (Z τ) := fun τ => (hcoordm i).measurable.comp (hXhm _)
    have hKZ : ProbabilityTheory.IsKolmogorovProcess Z Q 4 2 (K * ((N : ℝ) + 2) ^ 2).toNNReal := by
      refine ⟨fun σ τ => ?_, fun σ τ => ?_, by norm_num, by norm_num⟩
      · have e : borel (ℝ × ℝ) = (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
          BorelSpace.measurable_eq.symm
        rw [e]; exact (hZm σ).prodMk (hZm τ)
      · have hcl := dist_clampN_le (N : ℝ≥0) σ τ
        set cs := clampN N σ
        set ct := clampN N τ
        have hd : dist cs ct ≤ N := by
          rw [NNReal.dist_eq]
          have h1 := clampN_le (N : ℝ≥0) σ; have h2 := clampN_le (N : ℝ≥0) τ
          have h1' : (cs : ℝ) ≤ N := by exact_mod_cast h1
          have h2' : (ct : ℝ) ≤ N := by exact_mod_cast h2
          rw [abs_le]; constructor <;> linarith [cs.2, ct.2]
        calc ∫⁻ ω, edist (Z σ ω) (Z τ ω) ^ (4 : ℝ) ∂Q
            ≤ ∫⁻ ω, ‖Xh ct ω - Xh cs ω‖ₑ ^ 4 ∂Q := by
              refine lintegral_mono fun ω => ?_
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
              refine pow_le_pow_left₀ bot_le ?_ 4
              rw [← edist_eq_enorm_sub, edist_comm]
              exact PiLp.edist_apply_le _ _ i
          _ ≤ ENNReal.ofReal (B (dist cs ct)) := hXhmom cs ct
          _ ≤ ENNReal.ofReal (K * ((N : ℝ) + 2) ^ 2 * |σ - τ| ^ 2) := by
              apply ENNReal.ofReal_le_ofReal
              simp only [hB]
              have h3 : (dist cs ct + 2) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 2
              have h4 : dist cs ct ^ 2 ≤ |σ - τ| ^ 2 := by
                rw [NNReal.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hcl 2
              calc K * (dist cs ct + 2) ^ 2 * dist cs ct ^ 2
                  ≤ K * ((N : ℝ) + 2) ^ 2 * dist cs ct ^ 2 := by gcongr
                _ ≤ _ := by gcongr
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), edist_dist, Real.dist_eq,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ENNReal.ofReal_pow (abs_nonneg _)]
              rfl
    obtain ⟨Yc, hYc1, hYc2⟩ :=
      LevyStochCalc.Brownian.Continuity.kolmogorovChentsov_modification Q Z hKZ (by norm_num)
    exact ⟨Yc, hYc1, hYc2⟩
  choose Yc hYcc hYcX using hkc
  -- (7) the good event and the continuous version
  have hgood : ∀ᵐ ω ∂Q, (∀ (N : ℕ) (i : Fin d), Continuous (fun τ => Yc N i τ ω)) ∧
      (∀ (N : ℕ) (i : Fin d) (q : ℚ≥0), (q : ℝ≥0) ≤ (N : ℝ≥0) →
        Yc N i ((q : ℝ≥0) : ℝ) ω = ω (Encodable.encode q) i) := by
    have g1 : ∀ᵐ ω ∂Q, ∀ (N : ℕ) (i : Fin d), Continuous (fun τ => Yc N i τ ω) :=
      ae_all_iff.mpr fun N => ae_all_iff.mpr fun i => hYcc N i
    have g2 : ∀ᵐ ω ∂Q, ∀ (N : ℕ) (i : Fin d) (q : ℚ≥0), (q : ℝ≥0) ≤ (N : ℝ≥0) →
        Yc N i ((q : ℝ≥0) : ℝ) ω = ω (Encodable.encode q) i := by
      refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => ?_
      by_cases hq : (q : ℝ≥0) ≤ (N : ℝ≥0)
      · filter_upwards [hYcX N i ((q : ℝ≥0) : ℝ)] with ω hω _
        rw [hω, clampN_of_le hq, hXhq]
      · exact ae_of_all _ fun ω h => absurd h hq
    filter_upwards [g1, g2] with ω h1 h2 using ⟨h1, h2⟩
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  set G : Set (ℕ → EuclideanSpace ℝ (Fin d)) := Tᶜ with hG
  have hGm : MeasurableSet G := hTm.compl
  have hGgood : ∀ ω ∈ G, (∀ (N : ℕ) (i : Fin d), Continuous (fun τ => Yc N i τ ω)) ∧
      (∀ (N : ℕ) (i : Fin d) (q : ℚ≥0), (q : ℝ≥0) ≤ (N : ℝ≥0) →
        Yc N i ((q : ℝ≥0) : ℝ) ω = ω (Encodable.encode q) i) := by
    intro ω hω
    by_contra h
    exact hω (hTsub h)
  have hGae : ∀ᵐ ω ∂Q, ω ∈ G := by rw [ae_iff]; simpa [G] using hT0
  have hlim' : ∀ ω ∈ G, ∀ (N : ℕ) (t : ℝ≥0), t ≤ (N : ℝ≥0) →
      Tendsto (fun n => ω (Encodable.encode (qseq t n))) atTop
        (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc N i t ω))) := by
    intro ω hω N t htN
    obtain ⟨hc, hq⟩ := hGgood ω hω
    have heq : ∀ n, ω (Encodable.encode (qseq t n)) = (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun i => Yc N i (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) ω) := by
      intro n
      have hqN : ((qseq t n : ℚ≥0) : ℝ≥0) ≤ (N : ℝ≥0) := (qseq_le t n).trans htN
      conv_lhs => rw [euclid_eq_symm (ω (Encodable.encode (qseq t n)))]
      congr 1; funext i
      rw [hq N i (qseq t n) hqN]
    simp_rw [heq]
    refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp ?_
    exact tendsto_pi_nhds.mpr fun i => ((hc N i).tendsto _).comp (qseq_tendsto t)
  let Y : ℝ≥0 → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun t ω =>
    if ω ∈ G then limUnder atTop (fun n => ω (Encodable.encode (qseq t n))) else 0
  have hYval : ∀ ω ∈ G, ∀ (N : ℕ) (t : ℝ≥0), t ≤ (N : ℝ≥0) →
      Y t ω = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc N i t ω) := by
    intro ω hω N t htN
    simp only [Y, if_pos hω]
    exact (hlim' ω hω N t htN).limUnder_eq
  have hceil : ∀ t : ℝ≥0, t ≤ ((⌈(t : ℝ)⌉₊ : ℕ) : ℝ≥0) := by
    intro t; rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
  have hYconv : ∀ ω ∈ G, ∀ t, Tendsto (fun n => ω (Encodable.encode (qseq t n))) atTop
      (𝓝 (Y t ω)) := by
    intro ω hω t
    rw [hYval ω hω _ t (hceil t)]
    exact hlim' ω hω _ t (hceil t)
  have hYcont : ∀ ω, Continuous (fun t => Y t ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(t₀ : ℝ)⌉₊ + 1 := ⟨_, rfl⟩
      have hev : ∀ᶠ t in 𝓝 t₀, Y t ω =
          (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc N i t ω) := by
        have hlt : t₀ < (N : ℝ≥0) := by
          rw [← NNReal.coe_lt_coe, hN]; push_cast
          have := Nat.le_ceil (t₀ : ℝ); linarith
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact hYval ω hω N t (le_of_lt ht)
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      obtain ⟨hc, -⟩ := hGgood ω hω
      exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i => (hc N i).comp NNReal.continuous_coe)).continuousAt
    · have : (fun t => Y t ω) = fun _ => 0 := by funext t; simp [Y, hω]
      rw [this]; exact continuous_const
  have hYm : ∀ t, Measurable (Y t) := by
    intro t
    refine measurable_of_tendsto_metrizable' atTop (f := fun n ω =>
      if ω ∈ G then ω (Encodable.encode (qseq t n)) else 0) (fun n => ?_) ?_
    · exact Measurable.ite hGm (measurable_pi_apply _) measurable_const
    · rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ G
      · simp only [if_pos hω]; exact hYconv ω hω t
      · simp only [if_neg hω, Y]; exact tendsto_const_nhds
  have hYX : ∀ t, Y t =ᵐ[Q] Xh t := by
    intro t
    set N : ℕ := ⌈(t : ℝ)⌉₊
    filter_upwards [hGae, ae_all_iff.mpr fun i => hYcX N i (t : ℝ)] with ω hω hYt
    rw [hYval ω hω N t (hceil t)]
    conv_rhs => rw [euclid_eq_symm (Xh t ω)]
    congr 1; funext i
    rw [hYt i, clampN_of_le (hceil t)]
  -- approximation of `Xh t` by the rational coordinates
  have hXhapp : ∀ t m, ∫⁻ ω, ‖Xh t ω - ω (κ t m)‖ₑ ^ 4 ∂Q ≤
      ENNReal.ofReal (B ((1 / 16 : ℝ) ^ m)) := by
    intro t m
    have hae : ∀ᵐ ω ∂Q, Tendsto (fun M => ‖ω (κ t M) - ω (κ t m)‖ₑ ^ 4) atTop
        (𝓝 (‖Xh t ω - ω (κ t m)‖ₑ ^ 4)) := by
      filter_upwards [hconv t] with ω ht
      exact (ENNReal.continuous_pow 4).continuousAt.tendsto.comp
        (continuous_enorm.continuousAt.tendsto.comp ((hXh_tend t ω ht).sub tendsto_const_nhds))
    calc ∫⁻ ω, ‖Xh t ω - ω (κ t m)‖ₑ ^ 4 ∂Q
        = ∫⁻ ω, liminf (fun M => ‖ω (κ t M) - ω (κ t m)‖ₑ ^ 4) atTop ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω using hω.liminf_eq.symm
      _ ≤ liminf (fun M => ∫⁻ ω, ‖ω (κ t M) - ω (κ t m)‖ₑ ^ 4 ∂Q) atTop := by
          refine lintegral_liminf_le' fun M => ?_
          have h1 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => ω (κ t M) - ω (κ t m)) :=
            (measurable_pi_apply (κ t M)).sub (measurable_pi_apply (κ t m))
          exact (h1.enorm.pow_const 4).aemeasurable
      _ ≤ liminf (fun M => ENNReal.ofReal (B (dist (qs (κ t m)) (qs (κ t M))))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun M => hcoord _ _)
      _ = ENNReal.ofReal (B (dist (qs (κ t m)) t)) := by
          refine Tendsto.liminf_eq ?_
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            ((hBcont.tendsto _).comp (tendsto_const_nhds.dist (hκt t)))
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hBmono _ _ dist_nonneg (hκ t m))
  have hB0lim : Tendsto (fun m : ℕ => B ((1 / 16 : ℝ) ^ m)) atTop (𝓝 0) := by
    have h := (hBcont.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
    have e : B 0 = 0 := by simp [hB]
    rw [e] at h
    exact h
  refine ⟨φ, hφ, ℕ → EuclideanSpace ℝ (Fin d), inferInstance, Q, inferInstance, Y,
    measurable_uncurry_of_continuous_of_measurable hYcont hYm, hYcont, ?_, ?_⟩
  · intro s t
    calc ∫⁻ ω, ‖Y t ω - Y s ω‖ₑ ^ 4 ∂Q = ∫⁻ ω, ‖Xh t ω - Xh s ω‖ₑ ^ 4 ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hYX t, hYX s] with ω h1 h2 using by rw [h1, h2]
      _ ≤ _ := hXhmom s t
  · intro k t F
    have hψ : ∀ n, Measurable (fun w (i : Fin k) => X (φ n) (t i) w) :=
      fun n => measurable_pi_lambda _ fun i => hXt _ _
    have hψY : Measurable (fun ω (i : Fin k) => Y (t i) ω) :=
      measurable_pi_lambda _ fun i => hYm _
    let μn : ℕ → ProbabilityMeasure (Fin k → EuclideanSpace ℝ (Fin d)) := fun n =>
      ⟨(P (φ n)).map (fun w i => X (φ n) (t i) w), Measure.isProbabilityMeasure_map (hψ n).aemeasurable⟩
    let μY : ProbabilityMeasure (Fin k → EuclideanSpace ℝ (Fin d)) :=
      ⟨Q.map (fun ω i => Y (t i) ω), Measure.isProbabilityMeasure_map hψY.aemeasurable⟩
    have hmain : Tendsto μn atTop (𝓝 μY) := by
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      rintro f ⟨C₀, hC⟩ ⟨L, hL⟩
      have hfc : Continuous f := hL.continuous
      have hC0 : 0 ≤ C₀ := le_trans dist_nonneg (hC 0 0)
      have e1 : ∀ n, ∫ x, f x ∂(μn n : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
          ∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n) := fun n =>
        integral_map (hψ n).aemeasurable hfc.aestronglyMeasurable
      have e2 : ∫ x, f x ∂(μY : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
          ∫ ω, f (fun i => Y (t i) ω) ∂Q :=
        integral_map hψY.aemeasurable hfc.aestronglyMeasurable
      simp_rw [e1, e2]
      rw [Metric.tendsto_atTop]
      intro η hη
      set ρ : ℝ := η / (8 * ((L : ℝ) + 1)) with hρ
      have hρ0 : 0 < ρ := by positivity
      have hLρ : (L : ℝ) * ρ < η / 8 := by
        rw [hρ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [L.2]
      -- choose the rational scale
      have hβlim : Tendsto (fun m : ℕ => C₀ * (k * (B ((1 / 16 : ℝ) ^ m) / ρ ^ 4))) atTop
          (𝓝 0) := by
        have := ((hB0lim.div_const (ρ ^ 4)).const_mul (k : ℝ)).const_mul C₀
        simpa using this
      obtain ⟨m, hm⟩ := (hβlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8))).exists
      set β : ℝ := B ((1 / 16 : ℝ) ^ m) / ρ ^ 4 with hβ
      have hβ0 : 0 ≤ β := div_nonneg (hB0 _ (by positivity)) (by positivity)
      -- the bounded continuous functional of rational coordinates
      let g : (ℕ → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun ω => f (fun i => ω (κ (t i) m)), hfc.comp (continuous_pi fun i => continuous_apply _)⟩
        C₀ (fun x y => hC _ _)
      have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        hlimφ) g
      have hBm0 : 0 ≤ B ((1 / 16 : ℝ) ^ m) := hB0 _ (by positivity)
      have hMk : ∀ (Ω' : Type) (mm : MeasurableSpace Ω') (ν' : @Measure Ω' mm)
          (h : Ω' → EuclideanSpace ℝ (Fin d)),
          Measurable h → ∫⁻ w, ‖h w‖ₑ ^ 4 ∂ν' ≤ ENNReal.ofReal (B ((1 / 16 : ℝ) ^ m)) →
          ν' {w | ρ < ‖h w‖} ≤ ENNReal.ofReal β := by
        intro Ω' mm ν' h hh hle
        refine (meas_lt_norm_le hh hρ0).trans ?_
        rw [hβ, ENNReal.ofReal_div_of_pos (by positivity)]
        exact ENNReal.div_le_div_right hle _
      -- (D1) replace times by rational times for the approximants
      have hD1 : ∀ n, |∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n) -
          ∫ w, f (fun i => X (φ n) (qs (κ (t i) m)) w) ∂P (φ n)| ≤ L * ρ + C₀ * (k * β) := by
        intro n
        refine integral_lip_diff f hC hL _ _ (hψ n)
          (measurable_pi_lambda _ fun i => hXt _ _) hρ0 hβ0 (fun i => ?_)
        refine hMk _ _ _ _ ((hXt _ _).sub (hXt _ _)) ((hmom (φ n) _ _).trans ?_)
        exact ENNReal.ofReal_le_ofReal (hBmono _ _ dist_nonneg (hκ _ _))
      -- (D3) the same for the limit
      have hYXall : ∀ᵐ ω ∂Q, ∀ i, Y (t i) ω = Xh (t i) ω := ae_all_iff.mpr fun i => hYX (t i)
      have hD3 : |∫ ω, f (fun i => Xh (t i) ω) ∂Q - ∫ ω, f (fun i => ω (κ (t i) m)) ∂Q| ≤
          L * ρ + C₀ * (k * β) := by
        refine integral_lip_diff f hC hL _ _ (measurable_pi_lambda _ fun i => hXhm _)
          (measurable_pi_lambda _ fun i => measurable_pi_apply _) hρ0 hβ0 (fun i => ?_)
        exact hMk _ _ _ _ ((hXhm _).sub (measurable_pi_apply _)) (hXhapp _ _)
      have hYeq : ∫ ω, f (fun i => Y (t i) ω) ∂Q = ∫ ω, f (fun i => Xh (t i) ω) ∂Q := by
        refine integral_congr_ae ?_
        filter_upwards [hYXall] with ω hω
        simp only [hω]
      -- (D2) weak convergence at rational times
      have hD2 : Tendsto (fun n => ∫ w, f (fun i => X (φ n) (qs (κ (t i) m)) w) ∂P (φ n)) atTop
          (𝓝 (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)) := by
        have e3 : ∀ n, ∫ ω, g ω ∂(νs (φ n) : Measure (ℕ → EuclideanSpace ℝ (Fin d))) =
            ∫ w, f (fun i => X (φ n) (qs (κ (t i) m)) w) ∂P (φ n) := fun n =>
          integral_map (hΦ _).aemeasurable g.continuous.aestronglyMeasurable
        simp_rw [e3] at hg
        exact hg
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hD2) (η / 4) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h2 := hN n hn
      have h1 := hD1 n
      rw [Real.dist_eq] at h2 ⊢
      rw [hYeq]
      have := abs_sub_le (∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n))
        (∫ w, f (fun i => X (φ n) (qs (κ (t i) m)) w) ∂P (φ n))
        (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)
      have := abs_sub_le (∫ w, f (fun i => X (φ n) (t i) w) ∂P (φ n))
        (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q) (∫ ω, f (fun i => Xh (t i) ω) ∂Q)
      rw [abs_sub_comm (∫ ω, f (fun i => ω (κ (t i) m)) ∂Q)] at this
      linarith
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmain) F
    have e1 : ∀ n, ∫ x, F x ∂(μn n : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
        ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n) := fun n =>
      integral_map (hψ n).aemeasurable F.continuous.aestronglyMeasurable
    have e2 : ∫ x, F x ∂(μY : Measure (Fin k → EuclideanSpace ℝ (Fin d))) =
        ∫ ω, F (fun i => Y (t i) ω) ∂Q :=
      integral_map hψY.aemeasurable F.continuous.aestronglyMeasurable
    simp_rw [e1, e2] at this
    exact this

end EthierKurtz.EX

open EthierKurtz.EX in
theorem solution {d : ℕ} (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ n (s t : ℝ≥0), dist s t ≤ 1 →
      ∫⁻ w, ‖X n t w - X n s w‖ₑ ^ 4 ∂P n ≤ ENNReal.ofReal (K * dist s t ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧ (∀ w, Continuous (fun t => Y t w)) ∧
          (∀ s t : ℝ≥0, ∫⁻ w, ‖Y t w - Y s w‖ₑ ^ 4 ∂Q ≤
            ENNReal.ofReal (K * (dist s t + 2) ^ 2 * dist s t ^ 2)) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) :=
  compactness Ωs P X hXm μ h0 K hK0 hK

