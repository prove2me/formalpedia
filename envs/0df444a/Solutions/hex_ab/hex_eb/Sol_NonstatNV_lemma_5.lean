-- Prove2me | solution 1 for NonstatNV.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T16:13:05.353581+00:00
-- url     : https://prove2.me/submissions/b2da4a81-7c5d-40fe-a95f-4bf4905517a0

import Definitions.hex_55.hex_24.Def_NonstatNV_Model_Standing
import Definitions.hex_2c.hex_97.Def_NonstatNV_Model_NoiseMGFBound
import Definitions.hex_60.hex_1e.Def_NonstatNV_Model_demandLaw
import Definitions.hex_4d.hex_69.Def_NonstatNV_windowSize
import Theorems.hex_99.hex_8e.Thm_NonstatNV_lemma_3

open MeasureTheory ProbabilityTheory NonstatNV

namespace SolNonstatNVLemma5

private lemma isTailSubGaussian_noise {M : Model} {δ : ℝ} (hδ : 0 < δ)
    (hnoise : M.NoiseMGFBound δ) {μ : ℕ → ℝ} {s : ℕ} (hμ : μ s ∈ Set.Icc M.μmin M.μmax) :
    IsTailSubGaussian ((M.demandLaw μ).map (fun ω => ω s - μ s)) δ := by
  intro x hx
  have hmp : MeasurePreserving (Function.eval s) (M.demandLaw μ) (M.D (μ s) : Measure ℝ) :=
    measurePreserving_eval_infinitePi (fun t => (M.D (μ t) : Measure ℝ)) s
  have hmap_eq : (M.demandLaw μ).map (fun ω => ω s - μ s) =
      ((M.D (μ s) : Measure ℝ)).map (fun d : ℝ => d - μ s) := by
    rw [← hmp.map_eq]
    change (M.demandLaw μ).map ((fun d : ℝ => d - μ s) ∘ (Function.eval s)) =
      ((M.demandLaw μ).map (Function.eval s)).map (fun d : ℝ => d - μ s)
    exact (Measure.map_map (by fun_prop : Measurable fun d : ℝ => d - μ s) (measurable_pi_apply s)).symm
  rw [hmap_eq, Measure.map_apply (by fun_prop : Measurable fun d : ℝ => d - μ s)
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  have ⟨hint, hle2⟩ := hnoise (μ s) hμ
  have hsub : (fun d : ℝ => d - μ s) ⁻¹' {y : ℝ | x < |y|} ⊆
      {d : ℝ | Real.exp (x ^ 2 / δ ^ 2) ≤ Real.exp ((d - μ s) ^ 2 / δ ^ 2)} := by
    intro d hd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hd ⊢
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
    have hsq : x ^ 2 < |d - μ s| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (d - μ s)]) hd
    rw [sq_abs] at hsq
    exact le_of_lt hsq
  have hmarkov := mul_meas_ge_le_lintegral₀
    (by fun_prop : AEMeasurable (fun d : ℝ => ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2)))
      (M.D (μ s) : Measure ℝ))
    (ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)))
  have hlint : ∫⁻ d, ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2)) ∂(M.D (μ s) : Measure ℝ) ≤ 2 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun d => le_of_lt (Real.exp_pos _))]
    calc
      ENNReal.ofReal (∫ d, Real.exp ((d - μ s) ^ 2 / δ ^ 2) ∂(M.D (μ s) : Measure ℝ))
          ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hle2
      _ = 2 := by norm_num
  have hmeas_le : (M.D (μ s) : Measure ℝ)
      {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
        ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / δ ^ 2)) := by
    have h1 : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) *
        (M.D (μ s) : Measure ℝ)
          {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
            ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤ 2 :=
      le_trans hmarkov hlint
    have hne0 : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hneTop : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 : (M.D (μ s) : Measure ℝ)
          {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
            ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤
        2 / ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneTop)).mpr (by rwa [mul_comm])
    refine le_trans h2 ?_
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]
  have hset_eq : {d : ℝ | Real.exp (x ^ 2 / δ ^ 2) ≤ Real.exp ((d - μ s) ^ 2 / δ ^ 2)} =
      {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
        ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (Real.exp_pos _))).symm
  exact le_trans (measure_mono (by rw [← hset_eq]; exact hsub)) hmeas_le

private lemma integral_abs_window_noise_le {M : Model} {δ : ℝ} (hδ : 0 < δ)
    (hM : M.Standing) (hnoise : M.NoiseMGFBound δ) {T n t : ℕ} (hn : 1 ≤ n)
    (ht1 : n + 1 ≤ t) (ht2 : t ≤ T) {μ : ℕ → ℝ}
    (hμ : ∀ s ∈ Finset.Icc 1 T, μ s ∈ Set.Icc M.μmin M.μmax) :
    Integrable (fun ω : ℕ → ℝ => |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)|)
      (M.demandLaw μ) ∧
    ∫ ω, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)| ∂(M.demandLaw μ) ≤
      12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ) := by
  let P : Measure (ℕ → ℝ) := M.demandLaw μ
  have : IsProbabilityMeasure P := by
    dsimp only [P, Model.demandLaw]
    infer_instance
  let idx : Fin n → ℕ := fun i => t - n + i.1
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    ext
    dsimp [idx] at hij
    omega
  have hidx_mem : ∀ i : Fin n, idx i ∈ Finset.Icc 1 T := by
    intro i
    simp only [Finset.mem_Icc, idx]
    omega
  let ε : Fin n → (ℕ → ℝ) → ℝ := fun i ω => ω (idx i) - μ (idx i)
  have hmeas : ∀ i, Measurable (ε i) := fun i => (measurable_pi_apply (idx i)).sub_const _
  have hind : iIndepFun ε P := by
    have hpi : iIndepFun (fun s (ω : ℕ → ℝ) => ω s) P :=
      ProbabilityTheory.iIndepFun_infinitePi
        (P := fun s => (M.D (μ s) : Measure ℝ)) (X := fun _ x => x) (by fun_prop)
    have hpre : iIndepFun (fun i (ω : ℕ → ℝ) => ω (idx i)) P :=
      hpi.precomp hidx_inj
    exact hpre.comp (fun i x => x - μ (idx i)) (fun i => measurable_id.sub_const _)
  have hmean : ∀ i, ∫ ω, ε i ω ∂P = 0 := by
    intro i
    have hmp : MeasurePreserving (Function.eval (idx i)) P (M.D (μ (idx i)) : Measure ℝ) :=
      measurePreserving_eval_infinitePi (fun s => (M.D (μ s) : Measure ℝ)) (idx i)
    have ⟨hint_d, hmean_d, _⟩ := hM.2.2.2.2.2 (μ (idx i)) (hμ (idx i) (hidx_mem i))
    have hcomp : ∫ ω, (ω (idx i) - μ (idx i)) ∂P =
        ∫ d, (d - μ (idx i)) ∂(M.D (μ (idx i)) : Measure ℝ) := by
      have h := MeasureTheory.integral_map (μ := P) (φ := Function.eval (idx i))
        (f := fun d : ℝ => d - μ (idx i))
        (measurable_pi_apply (idx i)).aemeasurable (by fun_prop)
      rw [hmp.map_eq] at h
      exact h.symm
    rw [show ∫ ω, ε i ω ∂P = ∫ ω, (ω (idx i) - μ (idx i)) ∂P from rfl, hcomp,
      integral_sub hint_d (integrable_const _), hmean_d, integral_const, probReal_univ, one_smul,
      sub_self]
  have htail : ∀ i, IsTailSubGaussian (P.map (ε i)) δ :=
    fun i => isTailSubGaussian_noise hδ hnoise (hμ (idx i) (hidx_mem i))
  have hsum_eq : ∀ ω : ℕ → ℝ,
      ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s) = ∑ i : Fin n, ε i ω := by
    intro ω
    have hsub : t - (t - n) = n := by omega
    rw [Finset.sum_Ico_eq_sum_range, hsub, ← Fin.sum_univ_eq_sum_range]
  let Z : (ℕ → ℝ) → ℝ := fun ω => |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)|
  have hZ_meas : Measurable Z := by
    have : Z = fun ω => |(1 / (n : ℝ)) * ∑ i : Fin n, ε i ω| := by
      ext ω; simp [Z, hsum_eq]
    rw [this]
    fun_prop
  have hZ_tail : ∀ x : ℝ, 0 ≤ x →
      P {ω | x < Z ω} ≤
        ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * x ^ 2) / (144 * Real.exp 1 * δ ^ 2))) := by
    intro x hx
    have hset : {ω | x < Z ω} = {ω | x < |(1 / (n : ℝ)) * ∑ i : Fin n, ε i ω|} := by
      ext ω; simp [Z, hsum_eq]
    rw [hset]
    exact NonstatNV.lemma_3 P n hn δ hδ ε hmeas hind hmean htail x hx
  let a : ℝ := (n : ℝ) / (144 * Real.exp 1 * δ ^ 2)
  have ha : 0 < a := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlc : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < Z ω} ∂volume := by
    have h := MeasureTheory.lintegral_eq_lintegral_meas_lt (μ := P)
      (ae_of_all _ fun ω => abs_nonneg _) hZ_meas.aemeasurable
    exact h
  have hgauss_val : ∫ x in Set.Ioi (0 : ℝ), 2 * Real.exp (-a * x ^ 2) ∂volume =
      Real.sqrt (Real.pi / a) := by
    rw [integral_const_mul, integral_gaussian_Ioi a]
    ring
  have hgauss_int : IntegrableOn (fun x : ℝ => 2 * Real.exp (-a * x ^ 2)) (Set.Ioi 0) volume := by
    have h := (integrable_exp_neg_mul_sq ha).integrableOn (s := Set.Ioi (0 : ℝ))
    exact h.const_mul 2
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
    rw [hlc]
    calc
      ∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < Z ω} ∂volume
          ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-a * x ^ 2)) ∂volume := by
            apply setLIntegral_mono_ae (by fun_prop)
            filter_upwards with x hx
            have h := hZ_tail x (le_of_lt hx)
            have hexp : -((n : ℝ) * x ^ 2) / (144 * Real.exp 1 * δ ^ 2) = -a * x ^ 2 := by
              dsimp only [a]; ring
            rwa [hexp] at h
      _ = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), 2 * Real.exp (-a * x ^ 2) ∂volume) :=
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgauss_int
              (ae_of_all _ fun x => by positivity)).symm
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by rw [hgauss_val]
  have hint_Z : Integrable Z P := by
    refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => abs_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_Z, ?_⟩
  have hint_le : ∫ ω, Z ω ∂P ≤ Real.sqrt (Real.pi / a) := by
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Z
      (ae_of_all _ fun ω => abs_nonneg _)
    have h2 : ENNReal.ofReal (∫ ω, Z ω ∂P) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
      rw [h1]; exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h2
  have hsqrt_eq : Real.sqrt (Real.pi / a) =
      12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [a]
    rw [div_div_eq_mul_div, Real.sqrt_div (by positivity)]
    congr 1
    have hprod : Real.pi * (144 * Real.exp 1 * δ ^ 2) =
        (12 * δ) ^ 2 * (Real.exp 1 * Real.pi) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rwa [hsqrt_eq] at hint_le

end SolNonstatNVLemma5

theorem solution (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ M : Model, M.Standing → M.NoiseMGFBound δ →
      ∀ T : ℕ, 1 ≤ T → ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ μ : ℕ → ℝ,
        (∀ t ∈ Finset.Icc 1 T, μ t ∈ Set.Icc M.μmin M.μmax) →
          ∫ ω, (∑ t ∈ Finset.Icc (windowSize T v κ + 1) T,
              |(1 / (windowSize T v κ : ℝ)) *
                ∑ s ∈ Finset.Ico (t - windowSize T v κ) t, (ω s - μ s)|) ∂(M.demandLaw μ) ≤
            C₃ * (T : ℝ) ^ ((3 + v) / 4) := by
  refine ⟨12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt κ, by positivity, ?_⟩
  intro M hM hnoise T hT v hv μ hμ
  set n := windowSize T v κ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hval_pos : 0 < κ * (T : ℝ) ^ ((1 - v) / 2) := by positivity
  have hn_le : κ * (T : ℝ) ^ ((1 - v) / 2) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr hval_pos
    omega
  have hterm : ∀ t ∈ Finset.Icc (n + 1) T,
      Integrable (fun ω : ℕ → ℝ => |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)|)
        (M.demandLaw μ) ∧
      ∫ ω, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)| ∂(M.demandLaw μ) ≤
        12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact SolNonstatNVLemma5.integral_abs_window_noise_le hδ hM hnoise hn_pos ht.1 ht.2 hμ
  rw [integral_finsetSum _ (fun t ht => (hterm t ht).1)]
  have hsum_le : ∑ t ∈ Finset.Icc (n + 1) T,
      ∫ ω, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)| ∂(M.demandLaw μ) ≤
      ((Finset.Icc (n + 1) T).card : ℝ) *
        (12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ)) := by
    calc
      ∑ t ∈ Finset.Icc (n + 1) T,
          ∫ ω, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)| ∂(M.demandLaw μ)
          ≤ ∑ _t ∈ Finset.Icc (n + 1) T,
              (12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ)) :=
            Finset.sum_le_sum (fun t ht => (hterm t ht).2)
      _ = ((Finset.Icc (n + 1) T).card : ℝ) *
            (12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ)) := by
            simp [nsmul_eq_mul]
  have hcard : ((Finset.Icc (n + 1) T).card : ℝ) ≤ (T : ℝ) := by
    have : (Finset.Icc (n + 1) T).card ≤ T := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt κ * (T : ℝ) ^ ((1 - v) / 4) ≤ Real.sqrt (n : ℝ) := by
    have hrhs : Real.sqrt (κ * (T : ℝ) ^ ((1 - v) / 2)) =
        Real.sqrt κ * (T : ℝ) ^ ((1 - v) / 4) := by
      rw [Real.sqrt_mul (le_of_lt hκ)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hTpos)]
      congr 1
      ring
    rw [← hrhs]
    exact Real.sqrt_le_sqrt hn_le
  have hdiv_le : 12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ) ≤
      12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / (Real.sqrt κ * (T : ℝ) ^ ((1 - v) / 4)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_le
  calc
    ∑ t ∈ Finset.Icc (n + 1) T,
        ∫ ω, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (ω s - μ s)| ∂(M.demandLaw μ)
        ≤ ((Finset.Icc (n + 1) T).card : ℝ) *
            (12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt (n : ℝ)) := hsum_le
    _ ≤ (T : ℝ) * (12 * δ * Real.sqrt (Real.exp 1 * Real.pi) /
          (Real.sqrt κ * (T : ℝ) ^ ((1 - v) / 4))) := by
          gcongr
    _ = 12 * δ * Real.sqrt (Real.exp 1 * Real.pi) / Real.sqrt κ * (T : ℝ) ^ ((3 + v) / 4) := by
          have hTpow : (T : ℝ) / (T : ℝ) ^ ((1 - v) / 4) = (T : ℝ) ^ ((3 + v) / 4) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
            rw [← Real.rpow_sub hTpos]
            congr 1
            ring
          rw [← hTpow]
          ring
