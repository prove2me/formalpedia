-- Prove2me | solution 1 for MBRLGuarantees.chiSq_occ_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:34:39.774564+00:00
-- url     : https://prove2.me/submissions/4ff5103e-2920-4882-a445-eacc7e609bac

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S : Type*} [MeasurableSpace S]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P P' : Kernel S S) [IsMarkovKernel P] [IsMarkovKernel P']
    (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) (hf : Measurable f) (F : ℝ)
    (hF : ∀ x, |f x| ≤ F) (hchi : Measurable fun x => chiSq (P' x) (P x))
    (hfin : chiSqTrans (discOcc γ P μ) P' P ≠ ∞) :
    let d1 := ENNReal.ofReal (1 - γ)⁻¹ * chiSqTrans (discOcc γ P μ) P' P ^ (1 / 2 : ℝ)
    let d2 := ENNReal.ofReal (1 - γ)⁻¹ *
      chiSqTrans (discOcc γ P ((discOcc γ P μ).bind P)) P' P ^ (1 / 2 : ℝ)
    ENNReal.ofReal |(∫ x, f x ∂(discOcc γ P' μ)) - ∫ x, f x ∂(discOcc γ P μ)| ≤
        d1 * ENNReal.ofReal F ∧
      ENNReal.ofReal |(∫ x, f x ∂(discOcc γ P' μ)) - ∫ x, f x ∂(discOcc γ P μ)| ≤
        d1 * (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(discOcc γ P ((discOcc γ P μ).bind P))) ^ (1 / 2 : ℝ) +
          d1 * d2 ^ (1 / 2 : ℝ) * ENNReal.ofReal F := by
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
  by_cases hz : F = 0
  · have hf0 : f = 0 := funext fun x => abs_eq_zero.mp (le_antisymm (hz ▸ hF x) (abs_nonneg _))
    simp [hf0]
  haveI := hprob P μ
  haveI := hprob P' μ
  have hbound (ν : Measure S) [IsProbabilityMeasure ν] : ‖∫ x, f x ∂ν‖ ≤ F := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := f) (Filter.Eventually.of_forall hF)
  have hrow : ∀ᵐ x ∂discOcc γ P μ, P' x ≪ P x := by
    have hfinite := ae_lt_top hchi hfin
    filter_upwards [hfinite] with x hx
    by_contra h
    simp [chiSq, h] at hx
  have cs (ν : Measure S) (u v : S → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ x, u x * v x ∂ν) ≤ (∫⁻ x, u x ^ 2 ∂ν) ^ (1/2 : ℝ) *
        (∫⁻ x, v x ^ 2 ∂ν) ^ (1/2 : ℝ) := by
    have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp hu.aemeasurable hv.aemeasurable
  have square (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r^2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have rowBound (p q : Measure S) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
      (hac : p ≪ q) (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ‖(∫ x, g x ∂p) - ∫ x, g x ∂q‖ₑ ≤ chiSq p q ^ (1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂q) ^ (1/2 : ℝ) := by
    have hint (ν : Measure S) [IsProbabilityMeasure ν] : Integrable g ν :=
      Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
    let r := fun x => (p.rnDeriv q x).toReal - 1
    have hr : Measurable r := (Measure.measurable_rnDeriv p q).ennreal_toReal.sub measurable_const
    have heq : (∫ x, g x ∂p) - ∫ x, g x ∂q = ∫ x, r x * g x ∂q := by
      simp only [r, sub_mul, one_mul]
      rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hac).mpr (hint p)) (hint q),
        integral_toReal_rnDeriv_mul hac]
    rw [heq, chiSq, if_pos hac]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simpa only [enorm_mul, square, r] using cs q (fun x => ‖r x‖ₑ) (fun x => ‖g x‖ₑ)
      hr.enorm hg.enorm
  have hright (P : Kernel S S) (n : ℕ) : iterKernel P (n+1) = iterKernel P n ∘ₖ P := by
    induction n with
    | zero => simp [iterKernel]
    | succ n ih =>
      conv_lhs => rw [iterKernel, ih, ← Kernel.comp_assoc]
      rfl
  have balance (P : Kernel S S) [IsMarkovKernel P] (η : Measure S) :
      discOcc γ P η = ENNReal.ofReal (1-γ) • η +
        ENNReal.ofReal γ • (P ∘ₘ discOcc γ P η) := by
    let ν (n : ℕ) := iterKernel P n ∘ₘ η
    have hz : ν 0 = η := Measure.bind_dirac
    have hsuc (n : ℕ) : ν (n+1) = P ∘ₘ ν n := Measure.comp_assoc.symm
    ext B hB
    have step (n : ℕ) : ∫⁻ x, P x B ∂(ν n) = ν (n+1) B := by
      rw [hsuc, Measure.bind_apply hB P.aemeasurable]
    simp only [discOcc, Measure.smul_apply, Measure.add_apply, Measure.sum_apply _ hB,
      Measure.bind_apply hB P.aemeasurable, lintegral_smul_measure, lintegral_sum_measure,
      smul_eq_mul]
    change ENNReal.ofReal (1-γ) * (∑' n, ENNReal.ofReal (γ^n) * ν n B) =
      ENNReal.ofReal (1-γ) * η B + ENNReal.ofReal γ * (ENNReal.ofReal (1-γ) *
        ∑' n, ENNReal.ofReal (γ^n) * ∫⁻ x, P x B ∂ν n)
    simp_rw [step]
    rw [tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal (γ^n) * ν n B) ENNReal.summable]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, hz, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg hγ0 _)]
    simp_rw [mul_right_comm (ENNReal.ofReal (γ ^ _)) (ENNReal.ofReal γ) _]
    rw [ENNReal.tsum_mul_right]
    rw [mul_add]
    ac_rfl
  have shift (T : Kernel S S) [IsMarkovKernel T] (η : Measure S) :
      T ∘ₘ discOcc γ T η = discOcc γ T (T ∘ₘ η) := by
    ext B hB
    have step (n : ℕ) : (T ∘ₘ (iterKernel T n ∘ₘ η)) = iterKernel T n ∘ₘ (T ∘ₘ η) := by
      rw [Measure.comp_assoc, Measure.comp_assoc]
      exact congrArg (fun k : Kernel S S => k ∘ₘ η) (hright T n)
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB, Measure.bind_apply hB
      T.aemeasurable, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    simpa only [Measure.bind_apply hB T.aemeasurable] using congrArg (fun m : Measure S => m B) (step n)
  let W : Kernel S S := ⟨fun x => discOcc γ P' (Measure.dirac x), by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB,
      Measure.dirac_bind (iterKernel P' _).measurable, smul_eq_mul]
    exact measurable_const.mul (Measurable.tsum fun n => measurable_const.mul
      ((iterKernel P' n).measurable_coe hB))⟩
  haveI : IsMarkovKernel W := ⟨fun x => hprob P' (Measure.dirac x)⟩
  have reprW (η : Measure S) : W ∘ₘ η = discOcc γ P' η := by
    ext B hB
    rw [Measure.bind_apply hB W.aemeasurable]
    change (∫⁻ x, discOcc γ P' (Measure.dirac x) B ∂η) = _
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul,
      Measure.dirac_bind (iterKernel P' _).measurable]
    rw [lintegral_const_mul, lintegral_tsum]
    · congr 1
      apply tsum_congr
      intro n
      rw [lintegral_const_mul, Measure.bind_apply hB (iterKernel P' n).aemeasurable]
      exact (iterKernel P' n).measurable_coe hB
    · exact fun n => (measurable_const.mul ((iterKernel P' n).measurable_coe hB)).aemeasurable
    · exact Measurable.tsum fun n => measurable_const.mul ((iterKernel P' n).measurable_coe hB)
  have rootSq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have integr (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B)
      (ν : Measure S) [IsFiniteMeasure ν] : Integrable g ν :=
    Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
  have mean (g : S → ℝ) (B : ℝ) (hb : ∀ x, |g x| ≤ B)
      (ν : Measure S) [IsProbabilityMeasure ν] : |∫ x, g x ∂ν| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := g) (Filter.Eventually.of_forall hb)
  have compInt (T : Kernel S S) [IsMarkovKernel T] (ν : Measure S) [IsProbabilityMeasure ν]
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂(T ∘ₘ ν)) = ∫ s, ∫ x, g x ∂T s ∂ν := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · rfl
    · exact integr g hg B hb _
  have joint (ν : Measure S) [IsProbabilityMeasure ν] (hν : chiSqTrans ν P' P ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ‖(∫ x, g x ∂(P' ∘ₘ ν)) - ∫ x, g x ∂(P ∘ₘ ν)‖ₑ ≤
        chiSqTrans ν P' P ^ (1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P ∘ₘ ν)) ^ (1/2 : ℝ) := by
    let v := fun x => ENNReal.ofReal (g x ^ 2)
    have hv : Measurable v := (hg.pow_const 2).ennreal_ofReal
    let a := fun x => chiSq (P' x) (P x)
    let b := fun x => ∫⁻ y, v y ∂P x
    have ha : Measurable a := hchi
    have hm : Measurable b := hv.lintegral_kernel
    have ki (T : Kernel S S) [IsMarkovKernel T] : Integrable (fun x => ∫ y, g y ∂T x) ν :=
      integr _ hg.stronglyMeasurable.integral_kernel.measurable B (fun x => mean _ _ hb _) _
    rw [compInt P' ν g hg B hb, compInt P ν g hg B hb, ← integral_sub (ki P') (ki P)]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono_ae (g := fun x => a x ^ (1/2 : ℝ) * b x ^ (1/2 : ℝ)) ?_) ?_)
    · filter_upwards [ae_lt_top ha hν] with x hx
      have hac : P' x ≪ P x := by
        by_contra h
        simp [a, chiSq, h] at hx
      exact rowBound _ _ hac g hg B hb
    · change (∫⁻ x, a x ^ (1/2 : ℝ) * b x ^ (1/2 : ℝ) ∂ν) ≤ _
      rw [show (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P ∘ₘ ν)) = ∫⁻ x, b x ∂ν from
        Measure.lintegral_bind P.aemeasurable hv.aemeasurable]
      simpa only [rootSq, chiSqTrans, a] using cs ν _ _ (ha.pow_const (1/2 : ℝ)) (hm.pow_const (1/2 : ℝ))
  have mix (ν η : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂(ENNReal.ofReal (1-γ) • ν + ENNReal.ofReal γ • η)) =
        (1-γ) * (∫ x, g x ∂ν) + γ * ∫ x, g x ∂η := by
    rw [integral_add_measure ((integr g hg B hb ν).smul_measure ENNReal.ofReal_ne_top)
      ((integr g hg B hb η).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le), ENNReal.toReal_ofReal hγ0]
    rfl
  have resolvent (η : Measure S) [IsProbabilityMeasure η] (g : S → ℝ) (hg : Measurable g)
      (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂discOcc γ P' η) - (∫ x, g x ∂discOcc γ P η) =
        (γ / (1-γ)) * ((∫ x, g x ∂(W ∘ₘ (P' ∘ₘ discOcc γ P η))) -
          ∫ x, g x ∂(W ∘ₘ (P ∘ₘ discOcc γ P η))) := by
    let ρ := discOcc γ P η
    haveI : IsProbabilityMeasure ρ := hprob P η
    have e := congrArg (fun m : Measure S => W ∘ₘ m) (balance P η)
    change W ∘ₘ ρ = _ at e
    simp only [Measure.comp_add, Measure.comp_smul] at e
    have t := congrArg (fun m : Measure S => ∫ x, g x ∂m) e
    change (∫ x, g x ∂(W ∘ₘ ρ)) = ∫ x, g x ∂(_ + _) at t
    rw [mix _ _ g hg B hb, reprW η] at t
    have u := balance P' ρ
    rw [shift, ← reprW, ← reprW] at u
    rw [u, mix _ _ g hg B hb] at t
    change _ - (∫ x, g x ∂ρ) = γ / (1-γ) * (_ - _) 
    field_simp [ne_of_gt (sub_pos.mpr hγ1)]
    linarith
  let D (η : Measure S) := ENNReal.ofReal (1-γ)⁻¹ * chiSqTrans (discOcc γ P η) P' P ^ (1/2 : ℝ)
  let restart (η : Measure S) := P ∘ₘ discOcc γ P η
  have restartProb (η : Measure S) [IsProbabilityMeasure η] : IsProbabilityMeasure (restart η) := by
    haveI := hprob P η
    dsimp [restart]
    infer_instance
  have strong (η : Measure S) [IsProbabilityMeasure η] (hη : chiSqTrans (discOcc γ P η) P' P ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ENNReal.ofReal |(∫ x, g x ∂discOcc γ P' η) - ∫ x, g x ∂discOcc γ P η| ≤
        D η * (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η)) ^ (1/2 : ℝ) := by
    let ρ := discOcc γ P η
    haveI : IsProbabilityMeasure ρ := hprob P η
    let u := fun x => ∫ y, g y ∂W x
    have hu : Measurable u := hg.stronglyMeasurable.integral_kernel.measurable
    have hj (x : S) : ENNReal.ofReal ((u x)^2) ≤ ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂W x := by
      have hc := cs (W x) (fun y => ‖g y‖ₑ) (fun _ => 1) hg.enorm measurable_const
      simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow, square] at hc
      have hh := (enorm_integral_le_lintegral_enorm (μ := W x) g).trans hc
      simpa only [square, rootSq] using pow_le_pow_left' hh 2
    have hv := joint ρ hη u hu B (fun x => mean _ _ hb _)
    have hvar : (∫⁻ x, ENNReal.ofReal ((u x)^2) ∂(P ∘ₘ ρ)) ≤
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η) := by
      rw [← reprW, Measure.lintegral_bind W.aemeasurable ((hg.pow_const 2).ennreal_ofReal.aemeasurable)]
      exact lintegral_mono hj
    rw [resolvent η g hg B hb, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_nonneg (div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)),
      compInt W _ g hg B hb, compInt W _ g hg B hb, ← Real.enorm_eq_ofReal_abs]
    unfold D
    rw [mul_assoc]
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hγ1.le (inv_nonneg.mpr (sub_nonneg.mpr hγ1.le))).trans_eq (one_mul _)
    · exact hv.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hvar (by norm_num)) _)
  have first (η : Measure S) [IsProbabilityMeasure η] (hη : chiSqTrans (discOcc γ P η) P' P ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb0 : 0 ≤ B) (hb : ∀ x, |g x| ≤ B) :
      ENNReal.ofReal |(∫ x, g x ∂discOcc γ P' η) - ∫ x, g x ∂discOcc γ P η| ≤ D η * ENNReal.ofReal B := by
    haveI := restartProb η
    haveI := hprob P' (restart η)
    refine (strong η hη g hg B hb).trans (mul_le_mul_right ?_ _)
    have h : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η)) ≤ ENNReal.ofReal (B^2) := by
      calc
        _ ≤ ∫⁻ _, ENNReal.ofReal (B^2) ∂discOcc γ P' (restart η) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.mp (hb x)).1 (abs_le.mp (hb x)).2)
        _ = _ := by simp
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow hb0, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hbound μ)
  have hFpos : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hz)
  have one := first μ hfin f hf F hF0 hF
  refine ⟨one, ?_⟩
  let η := restart μ
  haveI : IsProbabilityMeasure η := restartProb μ
  let m (T : Kernel S S) := ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂discOcc γ T η
  change _ ≤ D μ * m P ^ (1/2 : ℝ) + D μ * D η ^ (1/2 : ℝ) * ENNReal.ofReal F
  by_cases hd : D μ = 0
  · simpa only [hd, zero_mul, add_zero] using (show _ ≤ D μ * ENNReal.ofReal F from one)
  by_cases ht : chiSqTrans (discOcc γ P η) P' P = ∞
  · have hc : 0 < (1-γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ1)
    have e : D η = ∞ := by
      unfold D
      rw [ht, ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    simp [e, ENNReal.top_rpow_of_pos, ENNReal.mul_top, ENNReal.top_mul, hd, hFpos]
  have hb (x : S) : |f x ^ 2| ≤ F^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hF x)).1 (abs_le.mp (hF x)).2
  have hh := first η ht (fun x => f x^2) (hf.pow_const 2) (F^2) (sq_nonneg _) hb
  let I (T : Kernel S S) := ∫ x, f x^2 ∂discOcc γ T η
  have hI (T : Kernel S S) : 0 ≤ I T := integral_nonneg fun x => sq_nonneg _
  have eqI (T : Kernel S S) [IsMarkovKernel T] : ENNReal.ofReal (I T) = m T := by
    haveI := hprob T η
    exact ofReal_integral_eq_lintegral_ofReal (integr _ (hf.pow_const 2) _ hb _) (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hm : m P' ≤ m P + D η * ENNReal.ofReal (F^2) := by
    rw [← eqI, ← eqI]
    calc
      _ ≤ ENNReal.ofReal (I P + |I P' - I P|) := ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (I P' - I P)])
      _ = _ + ENNReal.ofReal |I P' - I P| := ENNReal.ofReal_add (hI _) (abs_nonneg _)
      _ ≤ _ := add_le_add_right hh _
  refine (strong μ hfin f hf F hF).trans ?_
  change D μ * m P' ^ (1/2 : ℝ) ≤ _
  rw [mul_assoc (D μ) (D η ^ (1/2 : ℝ)), ← mul_add]
  apply mul_le_mul_right
  refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans ((ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hF0, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  norm_num

end MBRLGuarantees
