-- Prove2me | solution 1 for BOLDSelect.Balance.bold_gammaRate_increment_lil_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:47.209127+00:00
-- url     : https://prove2.me/submissions/19d7e17a-f32f-4e80-88a6-e82c9e052629

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
import Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
import Theorems.hex_8b.hex_02.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_regular
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian
import Theorems.hex_9f.hex_d3.Thm_BOLDSelect_Balance_gammaRate_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma g4_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma g4_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  have hv := g4_spos s hs x
  field_simp
  push_cast
  ring

lemma g4_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (p : ℝ × ℝ) :
    p ∈ effDom Fam x := by
  unfold effDom
  have : {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [rateI_gaussian Fam s hs hFam]
    exact EReal.coe_ne_top _
  rw [this, interior_univ]
  trivial


lemma g4_conditions {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ) :
    ParameterSpace Fam μ (fun _ => Set.univ) (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption1 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption2 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧ Assumption3 Fam ∧
    (∀ x, ∀ q ∈ (fun _ => (Set.univ : Set ℝ)) x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ,
      |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|) := by
  have hI := rateI_gaussian Fam s hs hFam
  have hD := g4_rateD Fam s hs hFam
  have hE := g4_effDom Fam s hs hFam
  have hsp := g4_spos s hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ParameterSpace
    refine ⟨fun x => ⟨isOpen_univ, Set.ordConnected_univ, Set.subset_univ _, by simp⟩,
      fun x θ _ => ⟨?_, ?_⟩, fun x y θ _ θ' _ u _ => hE x _⟩
    · rw [hFam]
      exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := θ) (v := s x) 1)
    · rw [hFam]; exact integral_id_gaussianReal
  · -- Assumption 1
    intro x ε hε
    have hv := hsp x
    refine ⟨min (ε ^ 2 / (2 * (s x : ℝ))) (ε / s x), lt_min (by positivity) (by positivity),
      fun θ _ u hu => ⟨?_, fun _ => ?_⟩⟩
    · rw [hI]
      refine EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans ?_)
      have h1 : ε ^ 2 ≤ (u - θ) ^ 2 := by
        have := sq_abs (u - θ)
        nlinarith [abs_nonneg (u - θ)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · rw [hD, abs_div, abs_of_pos hv]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hu.le hv.le)
  · -- Assumption 2
    intro x
    have hv := hsp x
    refine ⟨fun θ _ u _ => ⟨?_, ?_⟩, fun ε hε => ?_⟩
    · have hf : (fun p : ℝ × ℝ => rateI Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (((p.1 - p.2) ^ 2 / (2 * (s x : ℝ)) : ℝ) : EReal) := by
        funext p; exact hI x p.1 p.2
      rw [hf]
      exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt
    · have hf : (fun p : ℝ × ℝ => rateD Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ) := by
        funext p; exact hD x p.1 p.2
      rw [hf]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ)).continuousAt
    · refine ⟨min 1 (ε * s x), lt_min one_pos (by positivity), fun θ _ u hu => ⟨?_, ?_⟩⟩
      · rw [hI]
        refine EReal.coe_lt_coe_iff.mpr ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : |u - θ| < 1 := hu.trans_le (min_le_left _ _)
        have h2 : |u - θ| < ε * s x := hu.trans_le (min_le_right _ _)
        have h3 : (u - θ) ^ 2 ≤ |u - θ| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        nlinarith
      · rw [hD, abs_div, abs_of_pos hv, div_lt_iff₀ hv]
        exact hu.trans_le (min_le_right _ _)
  · -- Assumption 3
    intro x y
    refine ⟨(s y : ℝ) / s x, div_pos (hsp y) (hsp x), fun u θ _ _ _ => le_of_eq ?_⟩
    rw [hD, hD, abs_div, abs_div, abs_of_pos (hsp x), abs_of_pos (hsp y), abs_sub_comm θ u]
    have := hsp x; have := hsp y
    field_simp
  · -- local non-degeneracy
    intro x q _
    refine ⟨1, one_pos, 1 / s x, by have := hsp x; positivity, 1 / s x, fun θ v _ _ => ?_⟩
    rw [hD, abs_div, abs_of_pos (hsp x)]
    constructor <;> apply le_of_eq <;> ring



lemma l2_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma l2_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact l2_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma l2_cmp (sv c : ℝ) (hsv : 0 ≤ sv) (hc : 0 < c) (n N : ℕ) (hn : 8 ≤ n)
    (h1 : c * n ≤ N) (h2 : N ≤ 2 * n) :
    Real.sqrt (2 * sv * Real.log (Real.log N) / N) ≤
      Real.sqrt (4 * sv / c) * Real.sqrt (Real.log (Real.log n) / n) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hn' : (0 : ℝ) < n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hL0, hL2⟩ := l2_loglog n hn
  have hLn : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
  rcases le_or_gt (Real.log (Real.log N)) 0 with hLN | hLN
  · have : 2 * sv * Real.log (Real.log N) / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hLN) hN.le
    exact this.trans (by positivity)
  · have hlogN : 0 < Real.log N := by
      rcases (Real.log_natCast_nonneg N).lt_or_eq with h | h
      · exact h
      · rw [← h, Real.log_zero] at hLN; exact absurd hLN (lt_irrefl 0)
    have hmono : Real.log (Real.log N) ≤ Real.log (Real.log (2 * n)) := by
      apply Real.log_le_log hlogN
      exact Real.log_le_log hN (by exact_mod_cast h2)
    have hLN2 : Real.log (Real.log N) ≤ 2 * Real.log (Real.log n) := hmono.trans hL2
    rw [div_le_iff₀ hN]
    calc 2 * sv * Real.log (Real.log N) ≤ 2 * sv * (2 * Real.log (Real.log n)) := by
          apply mul_le_mul_of_nonneg_left hLN2; positivity
      _ = 4 * sv / c * (Real.log (Real.log n) / n) * (c * n) := by field_simp; ring
      _ ≤ 4 * sv / c * (Real.log (Real.log n) / n) * N := by
          apply mul_le_mul_of_nonneg_left h1; positivity

lemma l7_H (sx sy a b a' b' : ℝ) (hsx : 0 < sx) (hsy : 0 < sy) (ha : 0 < a) (hb : 0 < b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    0 ≤ 1 / (2 * (sx / a' + sy / b')) - 1 / (2 * (sx / a + sy / b)) ∧
    1 / (2 * (sx / a' + sy / b')) - 1 / (2 * (sx / a + sy / b)) ≤
      (a' - a) / (2 * sx) + (b' - b) / (2 * sy) := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  set A := sx / a + sy / b with hA
  set A' := sx / a' + sy / b' with hA'
  have hApos : 0 < A := by positivity
  have hA'pos : 0 < A' := by positivity
  have hX : sx / a - sx / a' = sx * (a' - a) / (a * a') := by field_simp
  have hY : sy / b - sy / b' = sy * (b' - b) / (b * b') := by field_simp
  have hX0 : 0 ≤ sx * (a' - a) / (a * a') := by
    apply div_nonneg (mul_nonneg hsx.le (by linarith)) (by positivity)
  have hY0 : 0 ≤ sy * (b' - b) / (b * b') := by
    apply div_nonneg (mul_nonneg hsy.le (by linarith)) (by positivity)
  have hdiff : 1 / (2 * A') - 1 / (2 * A) = (sx * (a' - a) / (a * a')) / (2 * A * A') +
      (sy * (b' - b) / (b * b')) / (2 * A * A') := by
    rw [← add_div, ← hX, ← hY, hA, hA']; field_simp; ring
  rw [hdiff]
  refine ⟨by positivity, add_le_add ?_ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : sx / a ≤ A := by
      rw [hA]; have : 0 ≤ sy / b := by positivity
      linarith
    have h2 : sx / a' ≤ A' := by
      rw [hA']; have : 0 ≤ sy / b' := by positivity
      linarith
    have h3 : sx / a * (sx / a') ≤ A * A' := mul_le_mul h1 h2 (by positivity) hApos.le
    have h4 : sx * (a' - a) / (a * a') * (2 * sx) = 2 * (a' - a) * (sx / a * (sx / a')) := by
      field_simp
    rw [h4]
    have : 0 ≤ a' - a := by linarith
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : sy / b ≤ A := by
      rw [hA]; have : 0 ≤ sx / a := by positivity
      linarith
    have h2 : sy / b' ≤ A' := by
      rw [hA']; have : 0 ≤ sx / a' := by positivity
      linarith
    have h3 : sy / b * (sy / b') ≤ A * A' := mul_le_mul h1 h2 (by positivity) hApos.le
    have h4 : sy * (b' - b) / (b * b') * (2 * sy) = 2 * (b' - b) * (sy / b * (sy / b')) := by
      field_simp
    rw [h4]
    have : 0 ≤ b' - b := by linarith
    nlinarith

lemma l7_Hle (sx sy a b : ℝ) (hsx : 0 < sx) (hsy : 0 < sy) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ 1 / (2 * (sx / a + sy / b)) ∧ 1 / (2 * (sx / a + sy / b)) ≤ a / (2 * sx) := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ sy / b := by positivity
  have e : a * (2 * (sx / a + sy / b)) = 2 * sx + 2 * a * (sy / b) := by field_simp
  rw [e]; nlinarith

lemma l2_count_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
    sampleCount xs n z ≤ sampleCount xs t z + (n - t) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) z = sampleCount xs n z + if xs n = z then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsucc]
    split_ifs <;> omega

lemma l2_count_mono {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma l2_count_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma l7_R (n m : ℕ) (hn : 8 ≤ n) (hm : m ≤ n) :
    Real.sqrt (Real.log (Real.log ((n + m : ℕ) : ℝ)) / ((n + m : ℕ) : ℝ)) ≤
      2 * Real.sqrt (Real.log (Real.log n) / n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + m)
  have hnm2 : ((n + m : ℕ) : ℝ) ≤ 2 * n := by
    push_cast
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  obtain ⟨hL0, hL2⟩ := l2_loglog n hn
  have hLn : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
  have hlog1 : 0 < Real.log ((n + m : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hLnm : Real.log (Real.log ((n + m : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log n) := by
    refine le_trans (Real.log_le_log hlog1 (Real.log_le_log (by linarith) hnm2)) hL2
  have hLnm0 : 0 ≤ Real.log (Real.log ((n + m : ℕ) : ℝ)) := by
    have : Real.log 2 ≤ Real.log (Real.log ((n + m : ℕ) : ℝ)) := by
      have h8 := (l2_loglog (n + m) (by omega)).1
      exact h8
    exact le_trans (Real.log_nonneg (by norm_num)) this
  rw [show (2 : ℝ) * Real.sqrt (Real.log (Real.log n) / n) =
      Real.sqrt (4 * (Real.log (Real.log n) / n)) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have hnpos : (0 : ℝ) < n := by linarith
  calc Real.log (Real.log ((n + m : ℕ) : ℝ)) / ((n + m : ℕ) : ℝ)
      ≤ (2 * Real.log (Real.log n)) / n :=
        div_le_div₀ (by linarith) hLnm hnpos hnm
    _ ≤ 4 * (Real.log (Real.log n) / n) := by
        rw [mul_div_assoc]; nlinarith [div_nonneg hLn hnpos.le]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) → ∀ x y,
      |(gammaRate Fam (sampleCount (fun m => X m ω) (n + m))
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) (n + m)) x y).toReal / n -
        (gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) x y).toReal / n|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  have hFamP : ∀ x θ, IsProbabilityMeasure (Fam x θ) := by
    intro x θ; rw [hFam]; infer_instance
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  obtain ⟨h1, h2, h3, h4, h5⟩ := g4_conditions Fam s hs hFam μ
  have hH : ∀ x, μ x - 1 < μ x + 1 ∧ μ x ∈ Set.Ioo (μ x - 1) (μ x + 1) :=
    fun x => ⟨by linarith, by constructor <;> linarith⟩
  have hcons := bold_consistency_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5 W hW θ0
    (fun _ => Set.mem_univ _) X hX
  have hord := bold_sample_sizes_same_order_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5
    W hW θ0 (fun _ => Set.mem_univ _) X hX
  have hlilB := bold_sampleMean_lil_rate_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  filter_upwards [hcons, hord, hlilB] with ω hc ho hθ
  intro K hK
  obtain ⟨C1, hC1⟩ := hθ
  set xs : ℕ → Fin M := fun m => X m ω with hxs
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hN
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 (fun x k => W x k ω) xs n with hθdef
  have hKb : ∀ x y, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n y := by
    intro x y
    obtain ⟨B, hB1, hB2⟩ := exists_between (ho x y)
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hc y).eventually_gt_atTop 0] with n hn hp
    have h0 : (N n y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose B hB0 hBe using hKb
  set T : ℝ := 1 + ∑ x, ∑ y, B y x with hT
  have hT1 : 1 ≤ T := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => hB0 y x))
    linarith
  have hlin : ∀ᶠ n in atTop, ∀ x, (1 / T) * n ≤ N n x := by
    rw [eventually_all]; intro x
    have hall' : ∀ᶠ n in atTop, ∀ y, (N n y : ℝ) ≤ B y x * N n x := by
      rw [eventually_all]; intro y; exact hBe y x
    filter_upwards [hall'] with n hn
    have hsum : (n : ℝ) = ∑ y, (N n y : ℝ) := by
      have := sampleCount_sum xs n; exact_mod_cast this.symm
    have hle : (n : ℝ) ≤ (∑ y, B y x) * N n x := by
      rw [hsum, Finset.sum_mul]; exact Finset.sum_le_sum (fun y _ => hn y)
    have hKx : ∑ y, B y x ≤ T := by
      have hs1 : ∑ y, B y x ≤ ∑ x', ∑ y, B y x' :=
        Finset.single_le_sum (f := fun x' => ∑ y, B y x')
          (fun x' _ => Finset.sum_nonneg (fun y _ => hB0 y x')) (Finset.mem_univ x)
      linarith
    have hNx : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  -- `m ≤ n` eventually
  have hB1 : ∀ᶠ n : ℕ in atTop, K * Real.sqrt (n * Real.log (Real.log n)) ≤ n := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / (K ^ 2 + 1)) (by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h', eventually_ge_atTop 8] with n hn hn8
    have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_pos hlogpos, abs_of_pos (by linarith : (0 : ℝ) < n)] at hn
    have hL0 := (l2_loglog n hn8).1
    have hL : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
    have hLlog : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogpos; linarith
    have hK2 : K ^ 2 * Real.log (Real.log n) ≤ n := by
      have h1 : K ^ 2 * Real.log (Real.log n) ≤ K ^ 2 * (1 / (K ^ 2 + 1) * n) :=
        mul_le_mul_of_nonneg_left (hLlog.trans hn) (sq_nonneg K)
      have h2 : K ^ 2 * (1 / (K ^ 2 + 1) * n) ≤ n := by
        rw [show K ^ 2 * (1 / (K ^ 2 + 1) * n) = (K ^ 2 / (K ^ 2 + 1)) * n by ring]
        apply mul_le_of_le_one_left (by linarith)
        rw [div_le_one (by positivity)]; linarith
      linarith
    calc K * Real.sqrt (n * Real.log (Real.log n))
        = Real.sqrt (K ^ 2 * (n * Real.log (Real.log n))) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
      _ ≤ Real.sqrt ((n : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : 0 ≤ (n : ℝ) := by linarith
          nlinarith
      _ = n := Real.sqrt_sq (by linarith)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hC1
  set Q : ℝ := ∑ x, 1 / (s x : ℝ) with hQ
  have hQle : ∀ x, 1 / (s x : ℝ) ≤ Q := fun x =>
    Finset.single_le_sum (f := fun x => 1 / (s x : ℝ)) (fun x _ => (one_div_pos.2 (hsp x)).le)
      (Finset.mem_univ x)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun x _ => (one_div_pos.2 (hsp x)).le)
  set D : ℝ := ∑ x, ∑ y, |μ x - μ y| + 4 * |C1| with hD
  have hDle : ∀ x y, |μ x - μ y| + 4 * |C1| ≤ D := by
    intro x y
    have : |μ x - μ y| ≤ ∑ x, ∑ y, |μ x - μ y| :=
      (Finset.single_le_sum (f := fun y => |μ x - μ y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, |μ x - μ y|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ x))
    linarith
  have hD0 : 0 ≤ D := le_trans (by positivity) (hDle (⟨0, by omega⟩ : Fin M) ⟨0, by omega⟩)
  refine ⟨16 * |C1| * D * Q + D ^ 2 * Q * K, ?_⟩
  filter_upwards [hlin, hB1, eventually_ge_atTop 8, eventually_ge_atTop n1] with n hl hB hn8 hnn1
    m hm x y
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hmn : m ≤ n := by exact_mod_cast hm.trans hB
  set R := Real.sqrt (Real.log (Real.log n) / n) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : R ≤ 1 := by
    rw [hR, Real.sqrt_le_one, div_le_one hnpos]
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    have := Real.log_le_sub_one_of_pos hlogpos
    have := Real.log_le_sub_one_of_pos hnpos
    linarith
  -- sample means at both times
  have hρ : ∀ z, |θ n z - μ z| ≤ 2 * |C1| * R ∧ |θ (n + m) z - μ z| ≤ 2 * |C1| * R := by
    intro z
    have hA := hn1 n hnn1 z
    have hB' := hn1 (n + m) (by omega) z
    have hRnm := l7_R n m hn8 hmn
    constructor
    · refine hA.trans ?_
      have : C1 * R ≤ |C1| * R := mul_le_mul_of_nonneg_right (le_abs_self _) hR0
      nlinarith [abs_nonneg C1]
    · refine hB'.trans ?_
      calc C1 * Real.sqrt (Real.log (Real.log ((n + m : ℕ) : ℝ)) / ((n + m : ℕ) : ℝ))
          ≤ |C1| * Real.sqrt (Real.log (Real.log ((n + m : ℕ) : ℝ)) / ((n + m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
        _ ≤ |C1| * (2 * R) := mul_le_mul_of_nonneg_left hRnm (abs_nonneg _)
        _ = 2 * |C1| * R := by ring
  -- counts
  have hcnt : ∀ z, 0 < N n z ∧ N n z ≤ N (n + m) z ∧
      (N (n + m) z : ℝ) - N n z ≤ m ∧ (N (n + m) z : ℝ) ≤ 2 * n := by
    intro z
    have hz := hl z
    have hpos : (0 : ℝ) < N n z := lt_of_lt_of_le (by positivity) hz
    refine ⟨by exact_mod_cast hpos, l2_count_mono xs z (by omega), ?_, ?_⟩
    · have := l2_count_le_add xs z n (n + m) (by omega)
      have h' : (N (n + m) z : ℝ) ≤ N n z + m := by
        exact_mod_cast (show N (n + m) z ≤ N n z + m by simp only [hN]; omega)
      linarith
    · have := l2_count_le_self xs z (n + m)
      have h' : (N (n + m) z : ℝ) ≤ n + m := by exact_mod_cast this
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  obtain ⟨hxn, hxle, hxd, hx2⟩ := hcnt x
  obtain ⟨hyn, hyle, hyd, hy2⟩ := hcnt y
  have hxn' : 0 < N (n + m) x := lt_of_lt_of_le hxn hxle
  have hyn' : 0 < N (n + m) y := lt_of_lt_of_le hyn hyle
  -- closed forms
  have hg : ∀ t, 0 < N t x → 0 < N t y → (gammaRate Fam (N t) (θ t) x y).toReal =
      (θ t x - θ t y) ^ 2 * (1 / (2 * ((s x : ℝ) / N t x + (s y : ℝ) / N t y))) := by
    intro t hx hy
    rw [gammaRate_gaussian Fam s hs hFam _ _ x y hx hy, ENNReal.toReal_ofReal (by
      have := hsp x; have := hsp y
      have : (0 : ℝ) < N t x := by exact_mod_cast hx
      have : (0 : ℝ) < N t y := by exact_mod_cast hy
      positivity)]
    ring
  show |(gammaRate Fam (N (n + m)) (θ (n + m)) x y).toReal / n -
      (gammaRate Fam (N n) (θ n) x y).toReal / n| ≤ _
  rw [hg (n + m) hxn' hyn', hg n hxn hyn, ← sub_div, abs_div, abs_of_pos hnpos,
    div_le_iff₀ hnpos]
  set d := θ n x - θ n y with hd
  set d' := θ (n + m) x - θ (n + m) y with hd'
  set H := 1 / (2 * ((s x : ℝ) / N n x + (s y : ℝ) / N n y)) with hHdef
  set H' := 1 / (2 * ((s x : ℝ) / N (n + m) x + (s y : ℝ) / N (n + m) y)) with hH'def
  have hNx0 : (0 : ℝ) < N n x := by exact_mod_cast hxn
  have hNy0 : (0 : ℝ) < N n y := by exact_mod_cast hyn
  have hNxle : (N n x : ℝ) ≤ N (n + m) x := by exact_mod_cast hxle
  have hNyle : (N n y : ℝ) ≤ N (n + m) y := by exact_mod_cast hyle
  obtain ⟨hHH0, hHH⟩ := l7_H (s x) (s y) _ _ _ _ (hsp x) (hsp y) hNx0 hNy0 hNxle hNyle
  obtain ⟨hH'0, hH'le⟩ := l7_Hle (s x) (s y) _ _ (hsp x) (hsp y)
    (lt_of_lt_of_le hNx0 hNxle) (lt_of_lt_of_le hNy0 hNyle)
  -- bounds on `H'` and `H' - H`
  have hH'n : H' ≤ n * Q := by
    refine hH'le.trans ?_
    rw [div_le_iff₀ (by have := hsp x; positivity)]
    have := hQle x
    have e : n * Q * (2 * (s x : ℝ)) = 2 * n * (Q * s x) := by ring
    have hQs : 1 ≤ Q * s x := by
      have h := mul_le_mul_of_nonneg_right this (hsp x).le
      rwa [one_div_mul_cancel (ne_of_gt (hsp x))] at h
    nlinarith
  have hdH : H' - H ≤ m * Q := by
    refine hHH.trans ?_
    have hx' : ((N (n + m) x : ℝ) - N n x) / (2 * s x) ≤ m * (1 / s x) / 2 := by
      rw [div_le_iff₀ (by have := hsp x; positivity)]
      have : m * (1 / (s x : ℝ)) / 2 * (2 * s x) = m := by
        have := (hsp x).ne'; field_simp
      rw [this]; exact hxd
    have hy' : ((N (n + m) y : ℝ) - N n y) / (2 * s y) ≤ m * (1 / s y) / 2 := by
      rw [div_le_iff₀ (by have := hsp y; positivity)]
      have : m * (1 / (s y : ℝ)) / 2 * (2 * s y) = m := by
        have := (hsp y).ne'; field_simp
      rw [this]; exact hyd
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := mul_le_mul_of_nonneg_left (hQle x) hm0
    have := mul_le_mul_of_nonneg_left (hQle y) hm0
    linarith
  -- bounds on `d`, `d'`
  obtain ⟨hρx, hρx'⟩ := hρ x
  obtain ⟨hρy, hρy'⟩ := hρ y
  have hC1R : 2 * |C1| * R ≤ 2 * |C1| := by
    have := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 2 * |C1|); linarith
  have hdD : |d| ≤ D := by
    have e : d = (θ n x - μ x) + (μ x - μ y) - (θ n y - μ y) := by rw [hd]; ring
    rw [e]
    have := abs_sub (θ n x - μ x + (μ x - μ y)) (θ n y - μ y)
    have := abs_add_le (θ n x - μ x) (μ x - μ y)
    linarith [hDle x y]
  have hd'D : |d'| ≤ D := by
    have e : d' = (θ (n + m) x - μ x) + (μ x - μ y) - (θ (n + m) y - μ y) := by rw [hd']; ring
    rw [e]
    have := abs_sub (θ (n + m) x - μ x + (μ x - μ y)) (θ (n + m) y - μ y)
    have := abs_add_le (θ (n + m) x - μ x) (μ x - μ y)
    linarith [hDle x y]
  have hdd : |d' - d| ≤ 8 * |C1| * R := by
    have e : d' - d = (θ (n + m) x - μ x) - (θ n x - μ x) - ((θ (n + m) y - μ y) - (θ n y - μ y)) := by
      rw [hd, hd']; ring
    rw [e]
    have := abs_sub ((θ (n + m) x - μ x) - (θ n x - μ x)) ((θ (n + m) y - μ y) - (θ n y - μ y))
    have := abs_sub (θ (n + m) x - μ x) (θ n x - μ x)
    have := abs_sub (θ (n + m) y - μ y) (θ n y - μ y)
    linarith
  have hsq : |d' ^ 2 - d ^ 2| ≤ 8 * |C1| * R * (2 * D) := by
    rw [show d' ^ 2 - d ^ 2 = (d' - d) * (d' + d) by ring, abs_mul]
    apply mul_le_mul hdd _ (abs_nonneg _) (by positivity)
    have := abs_add_le d' d; linarith
  have hmK : (m : ℝ) ≤ K * (n * R) := by
    refine hm.trans (le_of_eq ?_)
    rw [hR, show (n : ℝ) * Real.log (Real.log n) = (n : ℝ) ^ 2 * (Real.log (Real.log n) / n) by
      field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
  calc |d' ^ 2 * H' - d ^ 2 * H| = |(d' ^ 2 - d ^ 2) * H' + d ^ 2 * (H' - H)| := by ring_nf
    _ ≤ |d' ^ 2 - d ^ 2| * H' + d ^ 2 * (H' - H) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hH'0, abs_of_nonneg (sq_nonneg d),
          abs_of_nonneg hHH0]
    _ ≤ (8 * |C1| * R * (2 * D)) * (n * Q) + D ^ 2 * (K * (n * R) * Q) := by
        apply add_le_add
        · exact mul_le_mul hsq hH'n hH'0 (by positivity)
        · have hd2 : d ^ 2 ≤ D ^ 2 := by
            rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hdD 2
          apply mul_le_mul hd2 (hdH.trans _) hHH0 (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hmK hQ0
    _ = (16 * |C1| * D * Q + D ^ 2 * Q * K) * R * n := by ring


