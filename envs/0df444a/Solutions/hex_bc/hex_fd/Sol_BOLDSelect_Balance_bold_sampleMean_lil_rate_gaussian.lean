-- Prove2me | solution 1 for BOLDSelect.Balance.bold_sampleMean_lil_rate_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:27.7632+00:00
-- url     : https://prove2.me/submissions/7edd3be3-73c5-4579-ba2d-37ad1a8add49

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
import Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
import Theorems.hex_8b.hex_02.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_regular
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_69.hex_d6.Thm_BOLDSelect_Balance_sampleMean_lil_gaussian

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
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x,
      |sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x - μ x|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  have hFamP : ∀ x θ, IsProbabilityMeasure (Fam x θ) := by
    intro x θ; rw [hFam]; infer_instance
  obtain ⟨h1, h2, h3, h4, h5⟩ := g4_conditions Fam s hs hFam μ
  have hH : ∀ x, μ x - 1 < μ x + 1 ∧ μ x ∈ Set.Ioo (μ x - 1) (μ x + 1) :=
    fun x => ⟨by linarith, by constructor <;> linarith⟩
  have hcons := bold_consistency_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5 W hW θ0
    (fun _ => Set.mem_univ _) X hX
  have hord := bold_sample_sizes_same_order_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5
    W hW θ0 (fun _ => Set.mem_univ _) X hX
  have hlil : ∀ᵐ ω ∂P, ∀ z, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, W z j ω) / k - μ z|
        ≤ (1 + 1) * Real.sqrt (2 * s z * Real.log (Real.log k) / k) := by
    rw [ae_all_iff]; intro z
    have hinj : Function.Injective (fun k : ℕ => (z, k)) := fun a b h => by simpa using h
    exact sampleMean_lil_gaussian P (μ z) (s z) (pos_iff_ne_zero.2 (hs z)) (W z) (hW.meas z)
      (iIndepFun.precomp (f := fun p : Fin M × ℕ => W p.1 p.2) (g := fun k : ℕ => (z, k))
        hinj hW.indep) (fun k => (hW.law z k).trans (hFam z (μ z))) 1 one_pos
  filter_upwards [hcons, hord, hlil] with ω hc ho hl
  set xs : ℕ → Fin M := fun m => X m ω with hxs
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hN
  have hK : ∀ x y, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n y := by
    intro x y
    obtain ⟨B, hB1, hB2⟩ := exists_between (ho x y)
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hc y).eventually_gt_atTop 0] with n hn hp
    have h0 : (N n y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose K hK0 hKe using hK
  set T : ℝ := 1 + ∑ x, ∑ y, K y x with hT
  have hT1 : 1 ≤ T := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => hK0 y x))
    linarith
  have hlin : ∀ᶠ n in atTop, ∀ x, (1 / T) * n ≤ N n x := by
    rw [eventually_all]; intro x
    have hall : ∀ᶠ n in atTop, ∀ y, (N n y : ℝ) ≤ K y x * N n x := by
      rw [eventually_all]; intro y; exact hKe y x
    filter_upwards [hall] with n hn
    have hsum : (n : ℝ) = ∑ y, (N n y : ℝ) := by
      have := sampleCount_sum xs n; exact_mod_cast this.symm
    have hle : (n : ℝ) ≤ (∑ y, K y x) * N n x := by
      rw [hsum, Finset.sum_mul]; exact Finset.sum_le_sum (fun y _ => hn y)
    have hKx : ∑ y, K y x ≤ T := by
      have hs1 : ∑ y, K y x ≤ ∑ x', ∑ y, K y x' :=
        Finset.single_le_sum (f := fun x' => ∑ y, K y x')
          (fun x' _ => Finset.sum_nonneg (fun y _ => hK0 y x')) (Finset.mem_univ x)
      linarith
    have hNx : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  -- LIL thresholds
  have hk0 : ∃ k0 : ℕ, ∀ z, ∀ k, k0 ≤ k → |(∑ j ∈ Finset.range k, W z j ω) / k - μ z|
        ≤ (1 + 1) * Real.sqrt (2 * s z * Real.log (Real.log k) / k) := by
    have h := (eventually_all.2 hl)
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 h
    exact ⟨k0, fun z k hk => hk0 k hk z⟩
  obtain ⟨k0, hk0⟩ := hk0
  set c : ℝ := 1 / T with hc
  have hcpos : 0 < c := by positivity
  set S : ℝ := ∑ x, (s x : ℝ) with hS
  refine ⟨2 * Real.sqrt (4 * S / c), ?_⟩
  have hcn : ∀ᶠ n : ℕ in atTop, (k0 : ℝ) ≤ c * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hcpos).eventually_ge_atTop _
  filter_upwards [hlin, hcn, eventually_ge_atTop 8] with n hn hcn' hn8 x
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hcz : c * n ≤ N n x := hn x
  have hNpos : (0 : ℝ) < N n x := lt_of_lt_of_le (by positivity) hcz
  have hN0 : N n x ≠ 0 := by intro h; rw [h] at hNpos; simp at hNpos
  have hN2 : N n x ≤ 2 * n := by
    have : N n x ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hge : k0 ≤ N n x := by exact_mod_cast hcn'.trans hcz
  have hsz : (s x : ℝ) ≤ S := Finset.single_le_sum (f := fun x => (s x : ℝ))
    (fun x _ => (s x).coe_nonneg) (Finset.mem_univ x)
  show |sampleMean θ0 (fun x k => W x k ω) xs n x - μ x| ≤ _
  rw [sampleMean, if_neg hN0]
  refine (hk0 x _ hge).trans ?_
  have h1 := l2_cmp (s x) c (s x).coe_nonneg hcpos n (N n x) hn8 hcz hN2
  have h2 : Real.sqrt (4 * (s x : ℝ) / c) ≤ Real.sqrt (4 * S / c) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hcpos.le)
  have hR0 : 0 ≤ Real.sqrt (Real.log (Real.log n) / n) := Real.sqrt_nonneg _
  calc (1 + 1) * Real.sqrt (2 * s x * Real.log (Real.log (N n x : ℝ)) / (N n x : ℝ))
      ≤ 2 * (Real.sqrt (4 * (s x : ℝ) / c) * Real.sqrt (Real.log (Real.log n) / n)) := by
        rw [one_add_one_eq_two]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 2 * (Real.sqrt (4 * S / c) * Real.sqrt (Real.log (Real.log n) / n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hR0) (by norm_num)
    _ = 2 * Real.sqrt (4 * S / c) * Real.sqrt (Real.log (Real.log n) / n) := by ring


