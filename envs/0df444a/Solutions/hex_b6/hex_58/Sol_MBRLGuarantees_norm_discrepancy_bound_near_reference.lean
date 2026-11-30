-- Prove2me | solution 1 for MBRLGuarantees.norm_discrepancy_bound_near_reference
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:27:31.908632+00:00
-- url     : https://prove2.me/submissions/3706d1fd-69c5-4565-a25d-e0c4e87c350b

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S A E : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ι : S → E) (hι : Function.Injective ι) (hιm : Measurable ι)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S × A → ℝ) (hRm : Measurable R) (hRb : ∃ C, ∀ x, |R x| ≤ C)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (pi piref : Kernel S A) [IsMarkovKernel pi]
    [IsMarkovKernel piref]
    (mstar mhat : S × A → S) (hmstar : Measurable mstar) (hmhat : Measurable mhat) (L : ℝ)
    (hL : ∀ s s', |stateValue γ R pi (Kernel.deterministic mhat hmhat) s -
      stateValue γ R pi (Kernel.deterministic mhat hmhat) s'| ≤ L * ‖ι s - ι s'‖)
    (δ : ℝ) (hδ : 0 ≤ δ) (hKL : Measurable fun s => klDiv (pi s) (piref s))
    (hd : dKL γ μ₀ (Kernel.deterministic mstar hmstar) pi piref ≤ ENNReal.ofReal δ)
    (B : ℝ) (hB : ∀ s, ‖ι s‖ ≤ B) :
    ENNReal.ofReal |value γ R μ₀ pi (Kernel.deterministic mhat hmhat) -
        value γ R μ₀ pi (Kernel.deterministic mstar hmstar)| ≤
      ENNReal.ofReal (kappa γ * L) *
          ∫⁻ s, ∫⁻ a, ENNReal.ofReal ‖ι (mhat (s, a)) - ι (mstar (s, a))‖ ∂(pi s)
            ∂(occ γ μ₀ piref (Kernel.deterministic mstar hmstar)) +
        ENNReal.ofReal (2 * kappa γ ^ 2 * L * δ * B) := by
  let e (s : S) : ℝ := ∫ a, ‖ι (mhat (s,a)) - ι (mstar (s,a))‖ ∂(pi s)
  have hm : Measurable (fun z => ‖ι (mhat z) - ι (mstar z)‖) :=
    ((hιm.comp hmhat).sub (hιm.comp hmstar)).norm
  have he : Measurable e := hm.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hnorm (z : S × A) : ‖ι (mhat z) - ι (mstar z)‖ ≤ 2 * B := by
    calc
      _ ≤ ‖ι (mhat z)‖ + ‖ι (mstar z)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hB (mhat z), hB (mstar z)]
  have hcenter (s : S) : |e s - B| ≤ B := by
    have hpos : 0 ≤ e s := integral_nonneg (fun _ => norm_nonneg _)
    have hub : ‖e s‖ ≤ 2 * B := by
      simpa [e] using norm_integral_le_of_norm_le_const (μ := pi s)
        (f := fun a => ‖ι (mhat (s,a)) - ι (mstar (s,a))‖)
        (Filter.Eventually.of_forall fun a => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hnorm (s,a)))
    rw [Real.norm_of_nonneg hpos] at hub
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have dual (ν ν' : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (hpos : 0 < B) :
      ENNReal.ofReal ((∫ x, e x ∂ν) - ∫ x, e x ∂ν') ≤ ENNReal.ofReal B * lOneDist ν ν' := by
    let g (s : S) := (e s - B) / B
    have hg : Measurable g := (he.sub measurable_const).div_const B
    have hgb (s : S) : |g s| ≤ 1 := by
      change |(e s - B) / B| ≤ 1
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hcenter s
    have hdual : ENNReal.ofReal ((∫ x, g x ∂ν) - ∫ x, g x ∂ν') ≤ lOneDist ν ν' :=
      le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgb le_rfl))
    have intE (m : Measure S) [IsProbabilityMeasure m] : Integrable e m :=
      Integrable.of_bound he.aestronglyMeasurable (2*B) (Filter.Eventually.of_forall fun s => by
        have hp : 0 ≤ e s := integral_nonneg (fun _ => norm_nonneg _)
        rw [Real.norm_of_nonneg hp]
        linarith [(abs_le.mp (hcenter s)).2])
    have eval (m : Measure S) [IsProbabilityMeasure m] :
        (∫ s, g s ∂m) = ((∫ s, e s ∂m) - B) / B := by
      simp [g, integral_div, integral_sub (intE m) (integrable_const B)]
    rw [eval, eval] at hdual
    calc
      _ = ENNReal.ofReal B * ENNReal.ofReal (((∫ s, e s ∂ν) - B)/B - ((∫ s, e s ∂ν') - B)/B) := by
        rw [← ENNReal.ofReal_mul hpos.le]
        congr 1
        field_simp
        ring
      _ ≤ _ := by gcongr
  have gap :
    ENNReal.ofReal |value γ R μ₀ pi (Kernel.deterministic mhat hmhat) -
        value γ R μ₀ pi (Kernel.deterministic mstar hmstar)| ≤
      ENNReal.ofReal (kappa γ * L) *
        ∫⁻ s, ∫⁻ a, ENNReal.ofReal ‖ι (mhat (s, a)) - ι (mstar (s, a))‖ ∂(pi s)
          ∂(occ γ μ₀ pi (Kernel.deterministic mstar hmstar)) := by
    obtain ⟨C, hC⟩ := hRb
    have hgeom := summable_geometric_of_lt_one hγ0 hγ1
    have hi (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (iterKernel P n) := by
      induction n with
      | zero => change IsMarkovKernel Kernel.id; infer_instance
      | succ n ih => change IsMarkovKernel (P ∘ₖ iterKernel P n); infer_instance
    have hr : Measurable (expReward R pi) := hRm.stronglyMeasurable.integral_kernel_prod_right'.measurable
    have hrb (s : S) : ‖expReward R pi s‖ ≤ C := by
      simpa [expReward] using norm_integral_le_of_norm_le_const
        (μ := pi s) (f := fun a => R (s,a)) (Filter.Eventually.of_forall fun a => hC (s,a))
    have ht (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) (s : S) :
        ‖γ^n * ∫ y, expReward R pi y ∂(iterKernel P n s)‖ ≤ γ^n*C := by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0 n)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ0 n)
      simpa using norm_integral_le_of_norm_le_const (μ := iterKernel P n s)
        (Filter.Eventually.of_forall hrb)
    have hsum (P : Kernel S S) [IsMarkovKernel P] (s : S) :
        Summable fun n : ℕ => γ^n * ∫ y, expReward R pi y ∂(iterKernel P n s) :=
      (hgeom.mul_right C).of_norm_bounded (fun n => ht P n s)
    have hV (N : Kernel (S × A) S) [IsMarkovKernel N] :
        Measurable (stateValue γ R pi N) := by
      letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
      exact Measurable.tsum fun n => measurable_const.mul
        (hr.stronglyMeasurable.integral_kernel (κ := iterKernel (stateKernel pi N) n)).measurable
    have hVB (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
        ‖stateValue γ R pi N s‖ ≤ (1-γ)⁻¹*C := by
      letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
      unfold stateValue
      calc
        _ ≤ ∑' n : ℕ, γ^n*C := tsum_of_norm_bounded (hgeom.mul_right C).hasSum (fun n => ht _ n s)
        _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1]
    have hpoint (s : S) (a : A) :
        |gapFn γ R pi (Kernel.deterministic mhat hmhat) (Kernel.deterministic mstar hmstar) s a| ≤
          L * ‖ι (mhat (s,a)) - ι (mstar (s,a))‖ := by
      simpa only [gapFn, Kernel.deterministic_apply, integral_dirac' _ _ (hV _).stronglyMeasurable]
        using hL (mhat (s,a)) (mstar (s,a))
    let Mh := Kernel.deterministic mhat hmhat
    let Ms := Kernel.deterministic mstar hmstar
    let G := gapFn γ R pi Mh Ms
    let ρ := occ γ μ₀ pi Ms
    let d (s : S) (a : A) := ‖ι (mhat (s,a)) - ι (mstar (s,a))‖
    have houter : ‖∫ s, ∫ a, G s a ∂(pi s) ∂ρ‖ₑ ≤
        ENNReal.ofReal L * ∫⁻ s, ∫⁻ a, ENNReal.ofReal (d s a) ∂(pi s) ∂ρ := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s => (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro a
      change ‖G s a‖ₑ ≤ ENNReal.ofReal L * ENNReal.ofReal ‖ι (mhat (s,a)) - ι (mstar (s,a))‖
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul' (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hpoint s a)
    have hκ : 0 ≤ kappa γ := div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)
    suffices hident : value γ R μ₀ pi Mh - value γ R μ₀ pi Ms =
        kappa γ * ∫ s, ∫ a, G s a ∂(pi s) ∂ρ by
      change ENNReal.ofReal |value γ R μ₀ pi Mh - value γ R μ₀ pi Ms| ≤ _
      rw [hident, abs_mul, abs_of_nonneg hκ, ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hκ,
        ← Real.enorm_eq_ofReal_abs, mul_assoc]
      gcongr
    let M := Ms
    let Mhat := Mh
    have hright (P : Kernel S S) (n : ℕ) : iterKernel P (n+1) = iterKernel P n ∘ₖ P := by
      induction n with
      | zero => simp [iterKernel]
      | succ n ih =>
        conv_lhs => rw [iterKernel, ih, ← Kernel.comp_assoc]
        rfl
    have hterm (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) :
        Measurable fun x => γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x) :=
      measurable_const.mul (hr.stronglyMeasurable.integral_kernel (κ := iterKernel P n)).measurable
    have hinter (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) [IsProbabilityMeasure ν] :
        (∫ x, ∑' n : ℕ, γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x) ∂ν) =
        ∑' n : ℕ, γ ^ n * ∫ x, ∫ y, expReward R pi y ∂(iterKernel P n x) ∂ν := by
      rw [← integral_tsum_of_summable_integral_norm]
      · simp_rw [integral_const_mul]
      · intro n
        exact Integrable.of_bound (hterm P n).aestronglyMeasurable _ (Filter.Eventually.of_forall (ht P n))
      · apply (hgeom.mul_right C).of_norm_bounded
        intro n
        simpa using norm_integral_le_of_norm_le_const (μ := ν)
          (f := fun x => ‖γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x)‖)
          (Filter.Eventually.of_forall fun x => (norm_norm _).le.trans (ht P n x))
    have hbell (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
        stateValue γ R pi N s = expReward R pi s +
          γ * ∫ x, stateValue γ R pi N x ∂(stateKernel pi N s) := by
      let P := stateKernel pi N
      letI : IsMarkovKernel P := by dsimp [P, stateKernel]; infer_instance
      change (∑' n : ℕ, γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n s)) = _
      rw [(hsum P s).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, iterKernel, Kernel.id_apply,
        integral_dirac' _ _ hr.stronglyMeasurable]
      congr 1
      unfold stateValue
      rw [hinter P (P s), ← tsum_mul_left]
      apply tsum_congr
      intro n
      change γ ^ (n+1) * (∫ y, expReward R pi y ∂(iterKernel P (n+1) s)) = _
      rw [hright, Kernel.integral_comp, pow_succ]
      · ring
      · exact Integrable.of_bound hr.aestronglyMeasurable C (Filter.Eventually.of_forall hrb)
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
    let ρ := discOcc γ P μ₀
    letI : IsMarkovKernel P := by dsimp [P, stateKernel]; infer_instance
    letI : IsProbabilityMeasure ρ := hprob P μ₀
    let V := stateValue γ R pi
    let K (N : Kernel (S × A) S) (U : Kernel (S × A) S) (s : S) :=
      ∫ x, V U x ∂(stateKernel pi N s)
    have intV (U : Kernel (S × A) S) [IsMarkovKernel U] (ν : Measure S) [IsFiniteMeasure ν] :
        Integrable (V U) ν := Integrable.of_bound (hV U).aestronglyMeasurable _ (Filter.Eventually.of_forall (hVB U))
    have intK (N U : Kernel (S × A) S) [IsMarkovKernel N] [IsMarkovKernel U]
        (ν : Measure S) [IsFiniteMeasure ν] : Integrable (K N U) ν := by
      letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
      apply Integrable.of_bound (hV U).stronglyMeasurable.integral_kernel.aestronglyMeasurable ((1-γ)⁻¹*C)
      exact Filter.Eventually.of_forall fun s => by
        simpa [K] using norm_integral_le_of_norm_le_const (μ := stateKernel pi N s)
          (f := V U) (Filter.Eventually.of_forall (hVB U))
    have hweak (U : Kernel (S × A) S) [IsMarkovKernel U] :
        (∫ x, V U x ∂ρ) = (1-γ) * value γ R μ₀ pi U + γ * ∫ s, K M U s ∂ρ := by
      have heq := congrArg (fun ν : Measure S => ∫ x, V U x ∂ν) (balance P)
      change (∫ x, V U x ∂ρ) = ∫ x, V U x ∂(_ + _) at heq
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure] at heq
      · simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le), ENNReal.toReal_ofReal hγ0,
          smul_eq_mul] at heq
        rw [heq]
        congr 2
        change (∫ x, V U x ∂(P ∘ₘ ρ)) = _
        rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
        · rfl
        · exact intV _ _
      · exact (intV U μ₀).smul_measure ENNReal.ofReal_ne_top
      · exact (intV U (P ∘ₘ ρ)).smul_measure ENNReal.ofReal_ne_top
    have hbint (U : Kernel (S × A) S) [IsMarkovKernel U] :
        (∫ x, V U x ∂ρ) = (∫ s, expReward R pi s ∂ρ) + γ * ∫ s, K U U s ∂ρ := by
      simp_rw [show V U = (fun s => expReward R pi s + γ * K U U s) from funext (hbell U)]
      rw [integral_add, integral_const_mul]
      · exact Integrable.of_bound hr.aestronglyMeasurable _ (Filter.Eventually.of_forall hrb)
      · exact (intK U U ρ).const_mul _
    have hstep (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
        K N Mhat s = ∫ a, ∫ x, V Mhat x ∂(N (s,a)) ∂(pi s) := by
      unfold K stateKernel
      rw [Kernel.snd_apply, integral_map measurable_snd.aemeasurable (hV Mhat).aestronglyMeasurable,
        ProbabilityTheory.integral_compProd]
      exact Integrable.of_bound ((hV Mhat).comp measurable_snd).aestronglyMeasurable _
          (Filter.Eventually.of_forall fun z => hVB Mhat z.2)
    have hint (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
        Integrable (fun a => ∫ x, V Mhat x ∂(N (s,a))) (pi s) := by
      apply Integrable.of_bound (((hV Mhat).stronglyMeasurable.integral_kernel).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable ((1-γ)⁻¹*C)
      exact Filter.Eventually.of_forall fun a => by
        simpa using norm_integral_le_of_norm_le_const (μ := N (s,a)) (f := V Mhat)
          (Filter.Eventually.of_forall (hVB Mhat))
    have hg (s : S) : (∫ a, gapFn γ R pi Mhat M s a ∂(pi s)) = K Mhat Mhat s - K M Mhat s := by
      rw [hstep, hstep, ← integral_sub (hint Mhat s) (hint M s)]
      rfl
    change value γ R μ₀ pi Mhat - value γ R μ₀ pi M = kappa γ * ∫ s, ∫ a, gapFn γ R pi Mhat M s a ∂(pi s) ∂ρ
    simp_rw [hg]
    change _ = kappa γ * ∫ s, K Mhat Mhat s - K M Mhat s ∂ρ
    rw [integral_sub (intK _ _ _) (intK _ _ _), kappa]
    field_simp [sub_ne_zero.mpr hγ1.ne']
    linarith [hweak Mhat, hweak M, hbint Mhat, hbint M]
  let M := Kernel.deterministic mstar hmstar
  let ρ := occ γ μ₀ pi M
  let σ := occ γ μ₀ piref M
  letI : IsMarkovKernel M := by dsimp [M]; infer_instance
  have occBound : lOneDist ρ σ ≤ ENNReal.ofReal (Real.sqrt 2 * kappa γ) * dKL γ μ₀ M pi piref := by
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
    let Q := stateKernel piref M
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
    let D := ENNReal.ofReal (Real.sqrt 2) * dKL γ μ₀ M pi piref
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
            ENNReal.ofReal (Real.sqrt 2) * klDiv (pi s) (piref s) ^ (1/2 : ℝ) := by
          change ENNReal.ofReal (K (stateKernel pi M) s - K (stateKernel piref M) s) ≤ _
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
      _ = ENNReal.ofReal (Real.sqrt 2 * kappa γ) * dKL γ μ₀ M pi piref := by
        unfold D
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ac_rfl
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
  have prob (q : Kernel S A) [IsMarkovKernel q] : IsProbabilityMeasure (occ γ μ₀ q M) := by
    letI : IsMarkovKernel (stateKernel q M) := by unfold stateKernel; infer_instance
    exact hprob _ _
  letI : IsProbabilityMeasure ρ := prob pi
  letI : IsProbabilityMeasure σ := prob piref
  have ep (s : S) : 0 ≤ e s := integral_nonneg fun _ => norm_nonneg _
  have eval (ν : Measure S) [IsProbabilityMeasure ν] :
      (∫⁻ s, ∫⁻ a, ENNReal.ofReal ‖ι (mhat (s,a)) - ι (mstar (s,a))‖ ∂(pi s) ∂ν) =
        ENNReal.ofReal (∫ s, e s ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall ep)]
    · apply lintegral_congr
      intro s
      symm
      apply ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall fun a => norm_nonneg _)
      apply Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2*B)
      exact Filter.Eventually.of_forall fun a => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hnorm (s,a))
    · apply Integrable.of_bound he.aestronglyMeasurable (2*B)
      exact Filter.Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (ep s)]
        linarith [(abs_le.mp (hcenter s)).2]
  apply gap.trans
  change _ * (∫⁻ s, _ ∂ρ) ≤ _ * (∫⁻ s, _ ∂σ) + _
  rw [eval ρ, eval σ]
  have hk : 0 ≤ kappa γ := div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)
  by_cases hc : 0 < kappa γ * L
  · by_cases hb : 0 < B
    · have H := (dual ρ σ hb).trans (mul_le_mul_right (occBound.trans
          (mul_le_mul_right hd _)) _)
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hk),
          ← ENNReal.ofReal_mul hb.le] at H
      have diff : (∫ s, e s ∂ρ) - ∫ s, e s ∂σ ≤ B * (Real.sqrt 2 * kappa γ * δ) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk) hδ))).mp H
      have hLpos : 0 ≤ L := by by_contra! hn; exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk hn.le)) hc
      rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hc.le,
        ← ENNReal.ofReal_add (mul_nonneg hc.le (integral_nonneg ep)) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      have hco := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hk) hδ
      nlinarith only [mul_le_mul_of_nonneg_left diff hc.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hco hb.le) hc.le]
    · have ez : e = 0 := funext fun s => le_antisymm (by
        change e s ≤ 0
        linarith [(abs_le.mp (hcenter s)).2]) (ep s)
      simp [ez]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hc)]

end MBRLGuarantees
