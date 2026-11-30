-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.sample_counts_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:44.00013+00:00
-- url     : https://prove2.me/submissions/c2f2f847-e4db-49d8-9eaa-9683884560dd

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_c0.hex_08.Thm_OnlineRealSampling_Exact_proposition_5_7
import Theorems.hex_30.hex_e6.Thm_OnlineRealSampling_Exact_proposition_5_11
import Theorems.hex_9c.hex_21.Thm_OnlineRealSampling_Exact_corollary_C_2
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F17Counts

lemma pmf_nonneg {O : CDFOracle} (hO : O.Valid) (x : ℕ) : 0 ≤ pmf O.F x := by
  unfold pmf cdfPrev
  split_ifs with h
  · subst h; simpa using hO.cdf.nonneg_zero
  · have := hO.cdf.mono (Nat.sub_le x 1); linarith

lemma F_le_one {O : CDFOracle} (hO : O.Valid) (x : ℕ) : O.F x ≤ 1 :=
  hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one x

lemma pmf_le_one {O : CDFOracle} (hO : O.Valid) (x : ℕ) : pmf O.F x ≤ 1 := by
  have h1 := F_le_one hO x
  unfold pmf cdfPrev
  split_ifs with h
  · linarith
  · have := hO.cdf.mono (Nat.zero_le (x - 1)); have := hO.cdf.nonneg_zero; linarith

lemma pmf_hasSum {O : CDFOracle} (hO : O.Valid) : HasSum (pmf O.F) 1 := by
  have hps : ∀ n, ∑ x ∈ Finset.range (n+1), pmf O.F x = O.F n := by
    intro n; induction n with
    | zero => simp [pmf, cdfPrev]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [pmf, cdfPrev]
  rw [hasSum_iff_tendsto_nat_of_nonneg (pmf_nonneg hO)]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa [hps] using hO.cdf.tendsto_one

lemma tsum_ofReal_pmf {O : CDFOracle} (hO : O.Valid) :
    ∑' x, ENNReal.ofReal (pmf O.F x) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (pmf_nonneg hO) (pmf_hasSum hO).summable,
    (pmf_hasSum hO).tsum_eq, ENNReal.ofReal_one]

lemma slog_ge_one (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact le_max_right _ _

lemma slog_nonneg (x : ℝ) : 0 ≤ slog x := le_trans zero_le_one (slog_ge_one x)

/-- The key real inequality. -/
lemma slog_split (x Δ p : ℝ) (hx : 0 ≤ x) (hΔ : 1 ≤ Δ) (hp : 0 < p) (hp1 : p ≤ 1) :
    slog (x + Δ / p) ≤ slog x + slog Δ + lg (1 / p) + 3 := by
  set a := max x (Real.exp 1)
  set b := max Δ (Real.exp 1)
  set q := 1 / p
  have he : (1:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have ha : Real.exp 1 ≤ a := le_max_right _ _
  have hb : Real.exp 1 ≤ b := le_max_right _ _
  have hq : 1 ≤ q := by rw [one_le_div hp]; exact hp1
  have hxa : x ≤ a := le_max_left _ _
  have hΔb : Δ ≤ b := le_max_left _ _
  have ha1 : 1 ≤ a := le_trans he ha
  have hb1 : 1 ≤ b := le_trans he hb
  have hbq : 1 ≤ b * q := by nlinarith
  have hkey : max (x + Δ / p) (Real.exp 1) ≤ (2 * a) * b * q := by
    have h1 : x + Δ / p ≤ (2 * a) * b * q := by
      have : Δ / p = Δ * q := by simp [q, div_eq_mul_inv]
      rw [this]
      have : Δ * q ≤ b * q := by nlinarith
      nlinarith
    have h2 : Real.exp 1 ≤ (2 * a) * b * q := by nlinarith
    exact max_le h1 h2
  have hpos : 0 < max (x + Δ / p) (Real.exp 1) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold slog
  have hlog := Real.log_le_log hpos hkey
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hlog
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : Real.log q ≤ lg q := by
    unfold lg Real.logb
    have : 0 ≤ Real.log q := Real.log_nonneg hq
    rw [le_div_iff₀ hl2p]; nlinarith
  linarith

/-- Integral over the whole space is at most the sum of the fibre integrals. -/
lemma lintegral_le_fibres (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (g : ℕ × (ℕ → Bool) → ℝ≥0∞)
    (hnull : stepMeasure M {p | sampleOn w O M Δ p = none} = 0) :
    ∫⁻ p, g p ∂(stepMeasure M) ≤ ∑' x, ∫⁻ p in sampleEvent w O M Δ x, g p ∂(stepMeasure M) := by
  have hcov : (Set.univ : Set (ℕ × (ℕ → Bool))) ⊆
      (⋃ x, sampleEvent w O M Δ x) ∪ {p | sampleOn w O M Δ p = none} := by
    intro p _
    rcases h : sampleOn w O M Δ p with _ | out
    · right; exact h
    · left; exact Set.mem_iUnion.2 ⟨out.X, out, h, rfl⟩
  calc ∫⁻ p, g p ∂(stepMeasure M) = ∫⁻ p in Set.univ, g p ∂(stepMeasure M) := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ p in (⋃ x, sampleEvent w O M Δ x) ∪ {p | sampleOn w O M Δ p = none}, g p ∂(stepMeasure M) :=
        lintegral_mono_set hcov
    _ ≤ ∫⁻ p in (⋃ x, sampleEvent w O M Δ x), g p ∂(stepMeasure M) +
          ∫⁻ p in {p | sampleOn w O M Δ p = none}, g p ∂(stepMeasure M) := lintegral_union_le _ _ _
    _ = ∫⁻ p in (⋃ x, sampleEvent w O M Δ x), g p ∂(stepMeasure M) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ _ := lintegral_iUnion_le _ _

/-- A generic fibre-sum bound. -/
lemma sum_bound (O : CDFOracle) (hO : O.Valid) (A : ℕ → ℝ) (Kp D : ℝ) (hKp : 0 ≤ Kp) (hD : 0 ≤ D)
    (I : ℕ → ℝ≥0∞)
    (hI : ∀ x, I x ≤ ENNReal.ofReal (Kp * (pmf O.F x * slog x + pmf O.F x * D +
        pmf O.F x * lg (1 / pmf O.F x) + 3 * pmf O.F x))) (C : ℝ)
    (hC : ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * lg (1 / pmf O.F i)) ≤
        ENNReal.ofReal C * ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i)) :
    ∑' x, I x ≤ ENNReal.ofReal Kp * ((1 + ENNReal.ofReal C) *
        ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) + ENNReal.ofReal D + 3) := by
  have hp := pmf_nonneg hO
  have hlg : ∀ x, 0 ≤ pmf O.F x * lg (1 / pmf O.F x) := by
    intro x
    rcases (hp x).lt_or_eq with h | h
    · apply mul_nonneg (hp x)
      unfold lg
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ h]; simpa using pmf_le_one hO x
    · rw [← h]; simp
  calc ∑' x, I x ≤ ∑' x, ENNReal.ofReal (Kp * (pmf O.F x * slog x + pmf O.F x * D +
        pmf O.F x * lg (1 / pmf O.F x) + 3 * pmf O.F x)) := ENNReal.tsum_le_tsum hI
    _ = ∑' x, ENNReal.ofReal Kp * (ENNReal.ofReal (pmf O.F x * slog x) +
          ENNReal.ofReal D * ENNReal.ofReal (pmf O.F x) +
          ENNReal.ofReal (pmf O.F x * lg (1 / pmf O.F x)) + 3 * ENNReal.ofReal (pmf O.F x)) := by
        congr 1; funext x
        have h1 : 0 ≤ pmf O.F x * slog x := mul_nonneg (hp x) (slog_nonneg _)
        have h2 : 0 ≤ pmf O.F x * D := mul_nonneg (hp x) hD
        have h3 := hlg x
        have h4 : 0 ≤ 3 * pmf O.F x := by linarith [hp x]
        rw [ENNReal.ofReal_mul hKp, ENNReal.ofReal_add (by positivity) h4,
          ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add h1 h2]
        rw [show ENNReal.ofReal (pmf O.F x * D) = ENNReal.ofReal D * ENNReal.ofReal (pmf O.F x) by
            rw [mul_comm, ENNReal.ofReal_mul hD],
          show ENNReal.ofReal (3 * pmf O.F x) = 3 * ENNReal.ofReal (pmf O.F x) by
            rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num]
    _ = ENNReal.ofReal Kp * (∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) +
          ENNReal.ofReal D * ∑' x, ENNReal.ofReal (pmf O.F x) +
          ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * lg (1 / pmf O.F i)) +
          3 * ∑' x, ENNReal.ofReal (pmf O.F x)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        rw [tsum_ofReal_pmf hO, mul_one, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) + ENNReal.ofReal D +
              ENNReal.ofReal C * ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) + 3 := by
                gcongr
          _ = _ := by ring

lemma one_le_S1 (O : CDFOracle) (hO : O.Valid) :
    1 ≤ ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) := by
  rw [← tsum_ofReal_pmf hO]
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.ofReal_le_ofReal
  have := slog_ge_one i
  have := pmf_nonneg hO i
  nlinarith

/-- An explicit cost function satisfying `CostBound`. -/
noncomputable def bigC (w : ℕ) (O : OracleAccess) (x ν : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (⌈x⌉₊ + 1), ∑ k ∈ Finset.range (⌈lg (max ν 1)⌉₊ + 2), (O.cost i k : ℝ)) +
    (arithCost w (max ⌈x⌉₊ ⌈max ν 1⌉₊) : ℝ)

lemma arithCost_mono (w : ℕ) {a b : ℕ} (h : a ≤ b) : arithCost w a ≤ arithCost w b := by
  unfold arithCost limbs bitLen
  have : Nat.size (a : ℤ).natAbs ≤ Nat.size (b : ℤ).natAbs := by
    simpa using Nat.size_le_size h
  have : Nat.size (a : ℤ).natAbs / w ≤ Nat.size (b : ℤ).natAbs / w := Nat.div_le_div_right this
  gcongr

lemma sum_mono_range (f : ℕ → ℕ → ℝ) (hf : ∀ i k, 0 ≤ f i k) {a a' b b' : ℕ} (ha : a ≤ a')
    (hb : b ≤ b') :
    ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, f i k ≤
      ∑ i ∈ Finset.range a', ∑ k ∈ Finset.range b', f i k := by
  calc _ ≤ ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b', f i k := by
        apply Finset.sum_le_sum; intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hb)
          (fun k _ _ => hf i k)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ha)
          (fun i _ _ => Finset.sum_nonneg (fun k _ => hf i k))

lemma lg_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : lg a ≤ lg b := by
  unfold lg; exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hab

lemma bigC_costBound (w : ℕ) (O : OracleAccess) : CostBound w O (bigC w O) where
  below_one := by
    intro x ν hν
    unfold bigC; rw [max_eq_right hν.le, max_self]
  mono_x := by
    intro x x' ν hx hxx' hν
    unfold bigC
    have h1 : ⌈x⌉₊ ≤ ⌈x'⌉₊ := Nat.ceil_mono hxx'
    gcongr ?_ + ?_
    · exact sum_mono_range _ (fun _ _ => Nat.cast_nonneg _) (by omega) le_rfl
    · exact_mod_cast arithCost_mono w (max_le_max h1 le_rfl)
  mono_ν := by
    intro x ν ν' hx hν hνν'
    unfold bigC
    have h1 : max ν 1 ≤ max ν' 1 := max_le_max hνν' le_rfl
    have h2 : ⌈lg (max ν 1)⌉₊ ≤ ⌈lg (max ν' 1)⌉₊ :=
      Nat.ceil_mono (lg_mono (le_max_right _ _) h1)
    gcongr ?_ + ?_
    · exact sum_mono_range _ (fun _ _ => Nat.cast_nonneg _) le_rfl (by omega)
    · exact_mod_cast arithCost_mono w (max_le_max le_rfl (Nat.ceil_mono h1))
  eval_le := by
    intro x ν hx hν i k hi hk
    unfold bigC
    have hlg : 0 ≤ lg (max ν 1) := by
      unfold lg; apply Real.logb_nonneg (by norm_num) (le_max_right _ _)
    have hi' : i < ⌈x⌉₊ + 1 := by
      have : (i : ℤ) ≤ (⌈x⌉₊ : ℤ) := by
        rw [Int.natCast_ceil_eq_ceil hx]; exact hi
      omega
    have hk' : k < ⌈lg (max ν 1)⌉₊ + 2 := by
      rw [max_eq_left hν] at hlg ⊢
      have : (k : ℤ) ≤ (⌈lg ν⌉₊ : ℤ) + 1 := by
        rw [Int.natCast_ceil_eq_ceil hlg]; exact hk
      omega
    have hnn : ∀ i k, (0:ℝ) ≤ (O.cost i k : ℝ) := fun _ _ => Nat.cast_nonneg _
    have hsingle : (O.cost i k : ℝ) ≤
        ∑ i ∈ Finset.range (⌈x⌉₊ + 1), ∑ k ∈ Finset.range (⌈lg (max ν 1)⌉₊ + 2), (O.cost i k : ℝ) := by
      calc (O.cost i k : ℝ) ≤ ∑ k ∈ Finset.range (⌈lg (max ν 1)⌉₊ + 2), (O.cost i k : ℝ) :=
            Finset.single_le_sum (f := fun k => (O.cost i k : ℝ)) (fun k _ => hnn i k)
              (Finset.mem_range.2 hk')
        _ ≤ _ := Finset.single_le_sum
              (f := fun i => ∑ k ∈ Finset.range (⌈lg (max ν 1)⌉₊ + 2), (O.cost i k : ℝ))
              (fun i _ => Finset.sum_nonneg (fun k _ => hnn i k)) (Finset.mem_range.2 hi')
    have : (0:ℝ) ≤ (arithCost w (max ⌈x⌉₊ ⌈max ν 1⌉₊) : ℝ) := Nat.cast_nonneg _
    linarith
  arith_le := by
    intro x ν hx hν
    unfold bigC
    rw [max_eq_left hν]
    have : (0:ℝ) ≤ ∑ i ∈ Finset.range (⌈x⌉₊ + 1),
        ∑ k ∈ Finset.range (⌈lg ν⌉₊ + 2), (O.cost i k : ℝ) :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _))
    linarith

end F17Counts

open F17Counts in
theorem solution :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ O : CDFOracle, O.Valid → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ →
      ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.space p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog Δ) +
            ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x)) ∧
        ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.calls p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x) ∧
        ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.ops p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x) := by
  obtain ⟨K7, hK7⟩ := proposition_5_7
  obtain ⟨c11, K11, K11', hK11⟩ := proposition_5_11
  obtain ⟨C, hC⟩ := corollary_C_2
  set Kp : ℝ := max (max K7 K11') 0 with hKp_def
  have hKp : 0 ≤ Kp := le_max_right _ _
  have hK7p : K7 ≤ Kp := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK11p : K11' ≤ Kp := le_trans (le_max_right _ _) (le_max_left _ _)
  set C' : ℝ := max C 0
  refine ⟨Kp * (5 + C'), ?_⟩
  intro w hw O hO M Δ hM hMΔ
  have hlaw := Aux.sample_law w O hO M Δ hM
  have hp := pmf_nonneg hO
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast le_trans hM hMΔ
  have hCsum := hC (pmf O.F) hp (pmf_hasSum hO)
  have hCsum' : ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * lg (1 / pmf O.F i)) ≤
      ENNReal.ofReal C' * ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i) :=
    le_trans hCsum (by gcongr; exact le_max_left _ _)
  have hS1 := one_le_S1 O hO
  set S1 := ∑' i : ℕ, ENNReal.ofReal (pmf O.F i * slog i)
  have hC'nn : 0 ≤ C' := le_max_right _ _
  have hfin : ENNReal.ofReal (Kp * (5 + C')) = ENNReal.ofReal Kp * (5 + ENNReal.ofReal C') := by
    rw [ENNReal.ofReal_mul hKp, ENNReal.ofReal_add (by norm_num) hC'nn]; norm_num
  -- per-fibre real bound helper
  have fibre : ∀ (D : ℝ) (Kf : ℝ) (Sx : ℕ → ℝ) (g : ℕ × (ℕ → Bool) → ℝ≥0∞), 0 ≤ D →
      Kf ≤ Kp → (∀ x, 0 ≤ Sx x) → (∀ x, 0 < pmf O.F x → Sx x ≤ slog x + D + lg (1 / pmf O.F x) + 3) →
      (∀ x, 0 < pmf O.F x → ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x, g p ∂(stepMeasure M) ≤
          ENNReal.ofReal (Kf * Sx x) * stepMeasure M (sampleEvent w O.toOracleAccess M Δ x)) →
      ∀ x, ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x, g p ∂(stepMeasure M) ≤
        ENNReal.ofReal (Kp * (pmf O.F x * slog x + pmf O.F x * D +
          pmf O.F x * lg (1 / pmf O.F x) + 3 * pmf O.F x)) := by
    intro D Kf Sx g hD hKf hSnn hSx hg x
    rcases (hp x).lt_or_eq with hpx | hpx
    · refine le_trans (hg x hpx) ?_
      rw [hlaw.2 x, ← ENNReal.ofReal_mul' (hp x)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hSx x hpx
      have hS0 := hSnn x
      calc Kf * Sx x * pmf O.F x ≤ Kp * Sx x * pmf O.F x := by
            have := mul_nonneg hS0 (hp x); nlinarith
        _ ≤ Kp * ((slog x + D + lg (1 / pmf O.F x) + 3) * pmf O.F x) := by
            rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hKp
            exact mul_le_mul_of_nonneg_right h1 (hp x)
        _ = _ := by ring
    · have h0 : stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) = 0 := by
        rw [hlaw.2 x, ← hpx, ENNReal.ofReal_zero]
      rw [setLIntegral_measure_zero _ _ h0]; exact bot_le
  refine ⟨?_, ?_, ?_⟩
  · -- space
    have hfib := fibre (slog Δ) K11' (fun x => slog (x + Δ / pmf O.F x))
      (sampleRes w O.toOracleAccess M Δ Usage.space) (slog_nonneg _) hK11p (fun _ => slog_nonneg _)
      (fun x hpx => slog_split x Δ _ (Nat.cast_nonneg _) hΔ1 hpx (pmf_le_one hO x))
      (fun x hpx => (hK11 w hw O hO M Δ hM hMΔ x hpx).2)
    refine le_trans (lintegral_le_fibres w _ M Δ _ hlaw.1) ?_
    refine le_trans (sum_bound O hO (fun _ => 0) Kp (slog Δ) hKp (slog_nonneg _) _ hfib C' hCsum') ?_
    rw [hfin, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hD1 : 1 ≤ ENNReal.ofReal (slog Δ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (slog_ge_one _)
    have e : (5 + ENNReal.ofReal C') * (ENNReal.ofReal (slog Δ) + S1) =
        ((1 + ENNReal.ofReal C') * S1 + ENNReal.ofReal (slog Δ) + 3 * ENNReal.ofReal (slog Δ)) +
          (4 * S1 + ENNReal.ofReal C' * ENNReal.ofReal (slog Δ) + ENNReal.ofReal (slog Δ)) := by ring
    rw [e]; refine le_trans ?_ le_self_add
    gcongr
    calc (3:ℝ≥0∞) = 3 * 1 := by ring
      _ ≤ _ := by gcongr
  all_goals
    have hcalls := fun (x : ℕ) (hpx : 0 < pmf O.F x) =>
      hK7 w hw O (bigC w O.toOracleAccess) hO (bigC_costBound w _) M Δ hM hMΔ x hpx
    have hs1 : slog 1 = 1 := by
      unfold slog
      rw [max_eq_right (by have := Real.add_one_le_exp (1:ℝ); linarith), Real.log_exp]
    have hsplit : ∀ x : ℕ, 0 < pmf O.F x →
        slog (x + 1 / pmf O.F x) ≤ slog x + slog 1 + lg (1 / pmf O.F x) + 3 :=
      fun x hpx => slog_split x 1 _ (Nat.cast_nonneg _) le_rfl hpx (pmf_le_one hO x)
    have fin : ∀ g : ℕ × (ℕ → Bool) → ℝ≥0∞,
        (∀ x, 0 < pmf O.F x → ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x, g p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K7 * slog (x + 1 / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x)) →
        ∫⁻ p, g p ∂(stepMeasure M) ≤ ENNReal.ofReal (Kp * (5 + C')) * S1 := by
      intro g hg
      have hfib := fibre (slog 1) K7 (fun x => slog (x + 1 / pmf O.F x)) g (slog_nonneg _) hK7p
        (fun _ => slog_nonneg _) hsplit hg
      refine le_trans (lintegral_le_fibres w _ M Δ _ hlaw.1) ?_
      refine le_trans (sum_bound O hO (fun _ => 0) Kp (slog 1) hKp (slog_nonneg _) _ hfib C' hCsum') ?_
      rw [hfin, mul_assoc, hs1, ENNReal.ofReal_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : (5 + ENNReal.ofReal C') * S1 = ((1 + ENNReal.ofReal C') * S1 + 4 * S1) := by ring
      rw [e, add_assoc]
      gcongr
      calc (1:ℝ≥0∞) + 3 = 4 * 1 := by ring
        _ ≤ _ := by gcongr
  · exact fin _ (fun x hpx => (hcalls x hpx).2.1)
  · exact fin _ (fun x hpx => (hcalls x hpx).2.2)
