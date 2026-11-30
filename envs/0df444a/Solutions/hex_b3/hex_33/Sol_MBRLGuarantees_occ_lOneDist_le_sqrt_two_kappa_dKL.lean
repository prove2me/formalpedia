-- Prove2me | solution 1 for MBRLGuarantees.occ_lOneDist_le_sqrt_two_kappa_dKL
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:48:29.463578+00:00
-- url     : https://prove2.me/submissions/c28c0f5f-0866-4d12-ade8-233210f84232

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (M : Kernel (S × A) S) [IsMarkovKernel M] (pi pi' : Kernel S A) [IsMarkovKernel pi]
    [IsMarkovKernel pi'] (hKL : Measurable fun s => klDiv (pi s) (pi' s)) :
    lOneDist (occ γ μ₀ pi M) (occ γ μ₀ pi' M) ≤
      ENNReal.ofReal (Real.sqrt 2 * kappa γ) * dKL γ μ₀ M pi pi' := by
  have pinsker (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : A → ℝ) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
      ENNReal.ofReal ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) ≤
        ENNReal.ofReal (Real.sqrt 2) * klDiv μ ν ^ (1/2 : ℝ) := by
    by_cases hk : klDiv μ ν = ⊤
    · simp [hk, ENNReal.top_rpow_of_pos, ENNReal.mul_top, Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]
    obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hk
    let d := (∫ x, f x ∂μ) - ∫ x, f x ∂ν
    let g := fun x => d * (f x - ∫ y, f y ∂ν)
    have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hb)
    have hs := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable
      (μ := ν) (Filter.Eventually.of_forall fun x => abs_le.mp (hb x))
    have he : Integrable (fun x => Real.exp (g x)) ν := hs.integrable_exp_mul d
    have hg : Integrable g μ := (hi.sub (integrable_const _)).const_mul d
    letI : IsProbabilityMeasure (ν.tilted g) := isProbabilityMeasure_tilted he
    have ht := hac.trans (absolutelyContinuous_tilted he)
    have hn := ENNReal.toReal_nonneg (a := klDiv μ (ν.tilted g))
    rw [toReal_klDiv_of_measure_eq ht (by simp), integral_llr_tilted_right hac hg he hint,
      ← toReal_klDiv_of_measure_eq hac (by simp)] at hn
    have heq : (∫ x, g x ∂μ) = d*d := by
      simp [g, integral_const_mul, integral_sub hi (integrable_const _), d]
    rw [heq] at hn
    have hmg : (∫ x, Real.exp (g x) ∂ν) ≤ Real.exp (d^2/2) := by
      have hh := hs.mgf_le d
      norm_num [mgf, Real.norm_eq_abs] at hh
      exact hh
    have hpos : 0 < ∫ x, Real.exp (g x) ∂ν := integral_exp_pos he
    have hl := Real.log_le_log hpos hmg
    rw [Real.log_exp] at hl
    have hd : d ≤ Real.sqrt 2 * Real.sqrt (klDiv μ ν).toReal := by
      have heq' : (Real.sqrt 2 * Real.sqrt (klDiv μ ν).toReal)^2 = 2*(klDiv μ ν).toReal := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt ENNReal.toReal_nonneg]
      nlinarith [show 0 ≤ Real.sqrt 2 * Real.sqrt (klDiv μ ν).toReal by positivity,
        sq_nonneg (d - Real.sqrt 2 * Real.sqrt (klDiv μ ν).toReal)]
    have h := ENNReal.ofReal_le_ofReal hd
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), show Real.sqrt (klDiv μ ν).toReal = (klDiv μ ν).toReal ^ (1/2 : ℝ) from Real.sqrt_eq_rpow _,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hk] at h
    exact h
  have hi (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (iterKernel P n) := by
    induction n with
    | zero => change IsMarkovKernel Kernel.id; infer_instance
    | succ n ih => change IsMarkovKernel (P ∘ₖ iterKernel P n); infer_instance
  have hprob (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) [IsProbabilityMeasure ν] :
      IsProbabilityMeasure (discOcc γ P ν) := by
    have hmass (n : ℕ) : ν.bind (iterKernel P n) Set.univ = 1 := by
      change (iterKernel P n ∘ₘ ν) Set.univ = 1
      exact measure_univ
    constructor
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ,
      smul_eq_mul, hmass, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (pow_nonneg hγ0) (summable_geometric_of_lt_one hγ0 hγ1),
      tsum_geometric_of_lt_one hγ0 hγ1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ1.le),
      mul_inv_cancel₀ (sub_ne_zero.mpr hγ1.ne'), ENNReal.ofReal_one]
  have balance (P : Kernel S S) [IsMarkovKernel P] :
      discOcc γ P μ₀ = ENNReal.ofReal (1-γ) • μ₀ +
        ENNReal.ofReal γ • (P ∘ₘ discOcc γ P μ₀) := by
    let ν (n : ℕ) := iterKernel P n ∘ₘ μ₀
    have hz : ν 0 = μ₀ := Measure.bind_dirac
    have hsuc (n : ℕ) : ν (n+1) = P ∘ₘ ν n := Measure.comp_assoc.symm
    ext B hB
    have step (n : ℕ) : ∫⁻ x, P x B ∂(ν n) = ν (n+1) B := by
      rw [hsuc, Measure.bind_apply hB P.aemeasurable]
    simp only [discOcc, Measure.smul_apply, Measure.add_apply, Measure.sum_apply _ hB,
      Measure.bind_apply hB P.aemeasurable, lintegral_smul_measure, lintegral_sum_measure,
      smul_eq_mul]
    change ENNReal.ofReal (1-γ) * (∑' n, ENNReal.ofReal (γ^n) * ν n B) =
      ENNReal.ofReal (1-γ) * μ₀ B + ENNReal.ofReal γ * (ENNReal.ofReal (1-γ) *
        ∑' n, ENNReal.ofReal (γ^n) * ∫⁻ x, P x B ∂ν n)
    simp_rw [step]
    rw [tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal (γ^n) * ν n B) ENNReal.summable]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, hz, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg hγ0 _)]
    simp_rw [mul_right_comm (ENNReal.ofReal (γ ^ _)) (ENNReal.ofReal γ) _]
    rw [ENNReal.tsum_mul_right]
    rw [mul_add]
    ac_rfl
  let P := stateKernel pi M
  let Q := stateKernel pi' M
  let ρ := discOcc γ P μ₀
  let σ := discOcc γ Q μ₀
  letI : IsMarkovKernel P := by dsimp [P, stateKernel]; infer_instance
  letI : IsMarkovKernel Q := by dsimp [Q, stateKernel]; infer_instance
  letI : IsProbabilityMeasure ρ := hprob P μ₀
  letI : IsProbabilityMeasure σ := hprob Q μ₀
  let L := lOneDist ρ σ
  have testBound (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ)
      (hb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂ν| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := f)
      (Filter.Eventually.of_forall hb)
  have hL : L ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal 2)
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_le.mp (testBound ρ f hb)).2, (abs_le.mp (testBound σ f hb)).1]
  have test (f : S → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
      (∫ x, f x ∂ρ) - ∫ x, f x ∂σ ≤ L.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hL).mp
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hb le_rfl))
  have weak (T : Kernel S S) [IsMarkovKernel T] (f : S → ℝ) (hf : Measurable f)
      (hb : ∀ x, |f x| ≤ 1) :
      (∫ x, f x ∂discOcc γ T μ₀) = (1-γ)*(∫ x, f x ∂μ₀) +
        γ * ∫ s, ∫ x, f x ∂T s ∂discOcc γ T μ₀ := by
    letI := hprob T μ₀
    have hi' (ν : Measure S) [IsFiniteMeasure ν] : Integrable f ν :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
    conv_lhs => rw [balance T]
    rw [integral_add_measure ((hi' _).smul_measure ENNReal.ofReal_ne_top)
      ((hi' (T ∘ₘ discOcc γ T μ₀)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hγ0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le)]
    simp only [smul_eq_mul]
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · rfl
    · exact hi' _
  let D := ENNReal.ofReal (Real.sqrt 2) * dKL γ μ₀ M pi pi'
  have goal' : L ≤ ENNReal.ofReal (kappa γ) * D := by
    by_cases hz : γ = 0
    · subst γ
      refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ?_
      simp [ρ, σ, weak P f hf hb, weak Q f hf hb, kappa]
    have hkap : 0 < kappa γ := div_pos (lt_of_le_of_ne hγ0 (Ne.symm hz)) (sub_pos.mpr hγ1)
    by_cases hd : D = ⊤
    · simp [hd, ENNReal.mul_top, hkap]
    have hbase : L ≤ ENNReal.ofReal (γ*(D.toReal + L.toReal)) := by
      refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
      let K (T : Kernel S S) (s : S) := ∫ x, f x ∂T s
      have km (T : Kernel S S) [IsMarkovKernel T] : Measurable (K T) :=
        hf.stronglyMeasurable.integral_kernel.measurable
      have kb (T : Kernel S S) [IsMarkovKernel T] (s : S) : |K T s| ≤ 1 := testBound _ f hb
      have ki (T : Kernel S S) [IsMarkovKernel T] : Integrable (K T) ρ :=
        Integrable.of_bound (km T).aestronglyMeasurable 1 (Filter.Eventually.of_forall (kb T))
      let g (s : S) (a : A) := ∫ x, f x ∂M (s,a)
      have step (p : Kernel S A) [IsMarkovKernel p] (s : S) :
          K (stateKernel p M) s = ∫ a, g s a ∂p s := by
        unfold K stateKernel
        rw [Kernel.snd_apply, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
          ProbabilityTheory.integral_compProd]
        exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z => hb z.2)
      have row (s : S) : ENNReal.ofReal (K P s - K Q s) ≤
          ENNReal.ofReal (Real.sqrt 2) * klDiv (pi s) (pi' s) ^ (1/2 : ℝ) := by
        change ENNReal.ofReal (K (stateKernel pi M) s - K (stateKernel pi' M) s) ≤ _
        rw [step, step]
        apply pinsker
        · exact (hf.stronglyMeasurable.integral_kernel (κ := M)).measurable.comp measurable_prodMk_left
        · exact fun a => testBound _ f hb
      have hav : (∫ s, K P s ∂ρ) - ∫ s, K Q s ∂ρ ≤ D.toReal := by
        rw [← integral_sub (ki P) (ki Q), integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f := fun s => K P s - K Q s) ((ki P).sub (ki Q))]
        apply le_trans (sub_le_self _ ENNReal.toReal_nonneg)
        apply ENNReal.toReal_mono hd
        calc
          _ ≤ _ := lintegral_mono row
          _ = D := by rw [lintegral_const_mul _ (hKL.pow_const _)]; rfl
      have ht := test (K Q) (km Q) (kb Q)
      change (∫ x, f x ∂discOcc γ P μ₀) - (∫ x, f x ∂discOcc γ Q μ₀) ≤ _
      rw [weak P f hf hb, weak Q f hf hb]
      change (1-γ)*_ + γ*(∫ s, K P s ∂ρ) - ((1-γ)*_ + γ*(∫ s, K Q s ∂σ)) ≤ _
      linarith [mul_le_mul_of_nonneg_left (add_le_add hav ht) hγ0]
    have hh := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hγ0
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hbase
    rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul hkap.le]
    apply (ENNReal.le_ofReal_iff_toReal_le hL (mul_nonneg hkap.le ENNReal.toReal_nonneg)).mpr
    rw [kappa, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hγ1)]
    linarith
  calc
    L ≤ ENNReal.ofReal (kappa γ) * D := goal'
    _ = ENNReal.ofReal (Real.sqrt 2 * kappa γ) * dKL γ μ₀ M pi pi' := by
      unfold D
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      ac_rfl

end MBRLGuarantees
