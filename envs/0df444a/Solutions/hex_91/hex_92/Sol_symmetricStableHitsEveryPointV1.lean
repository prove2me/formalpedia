-- Prove2me | solution 1 for symmetricStableHitsEveryPointV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:14:07.756457+00:00
-- url     : https://prove2.me/submissions/5ad577cc-2e34-46f3-b4d4-d393f7620fcf

import Mathlib
import Mathlib.Probability.Distributions.Exponential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Theorems.hex_ae.hex_9b.Thm_nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
import Theorems.hex_da.hex_06.Thm_unitResolventDiscountedPointAndIntervalEntranceBoundsV1
import Theorems.hex_18.hex_17.Thm_realSourcePositivePointHittingLocusAdditiveV1
import Theorems.hex_2d.hex_fe.Thm_symmetricStableRateOneLocalMassPositiveNearZeroV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (Ψ : ℝ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ) * Ψ θ))
    (α c : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (hc : 0 < c)
    (hStable : ∀ θ : ℝ, Ψ θ = ((c * |θ| ^ α : ℝ) : ℂ)) :
    ∀ x : ℝ, 0 < P {w : Ω | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
  have unitExponentialObservationCharacteristicLawV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (Psi : ℝ → ℂ)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
          Complex.exp (-((t : ℝ) : ℂ) * Psi θ)) :
      ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
        (∀ θ, charFun M θ = (1 + Psi θ)⁻¹) ∧
        ∀ B : Set ℝ, MeasurableSet B → M B =
          ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1 := by
    let V : Measure ℝ := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let Q : Measure (ℝ × Ω) := V.prod P
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (tw : ℝ × Ω) := E ((fun t => X t tw.2), tw.1.toNNReal)
    have hZ : Measurable Z :=
      hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
        (measurable_real_toNNReal.comp measurable_fst))
    have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
      hX.2.2.2.2.mono (fun w hw t => hEval _ (fun u => (hw u).1) _)
    let M := Q.map Z
    have hM : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hZ.aemeasurable
    refine ⟨M,hM,?_,?_⟩
    · intro θ
      let f (x : ℝ) := Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
      have hf : Measurable f := by fun_prop
      have hnorm (x : ℝ) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp, Complex.mul_re,Complex.mul_im]
      have hFi : Integrable (f ∘ Z) Q := by
        apply (integrable_const (μ := Q) (1 : ℝ)).mono' (hf.comp hZ).aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun w => (hnorm (Z w)).le)
      have hP0 : 0 ≤ (Psi θ).re := by
        have hh := congrArg norm (hPsi 1 θ)
        simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp,
          Complex.neg_re] at hh
        have he : ‖∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          simp [Complex.norm_exp, Complex.mul_re,Complex.mul_im]
        exact neg_nonpos.mp (Real.exp_le_one_iff.mp (hh ▸ he))
      have hV0 : ∀ᵐ t : ℝ ∂V, 0 ≤ t := by
        rw [ae_iff]
        rw [show {a : ℝ | ¬0 ≤ a} = Iio 0 by ext a; exact not_le]
        unfold V expMeasure gammaMeasure
        rw [withDensity_apply _ measurableSet_Iio]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        exact exponentialPDF_of_neg ht
      rw [charFun_apply_real]
      change (∫ x, f x ∂Q.map Z) = _
      rw [integral_map hZ.aemeasurable hf.aestronglyMeasurable]
      have hprod : (∫ tw, f (Z tw) ∂Q) = ∫ t, ∫ w, f (Z (t,w)) ∂P ∂V := integral_prod _ hFi
      rw [hprod]
      have heq : (∫ t, ∫ w, f (Z (t,w)) ∂P ∂V) =
          ∫ t, Complex.exp (-(Psi θ) * (t : ℂ)) ∂V := by
        apply integral_congr_ae
        filter_upwards [hV0] with t ht
        have hi : (∫ w, f (Z (t,w)) ∂P) =
            ∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t.toNNReal w : ℂ)) ∂P := by
          apply integral_congr_ae
          filter_upwards [hZX] with w hw
          rw [hw t]
          unfold f
          congr 1
          ring
        rw [hi, hPsi, Real.coe_toNNReal t ht]
        congr 1
        ring
      rw [heq]
      simpa using Kyprianou.Ch06.exponentialClockComplexLaplaceTransform 1 (by norm_num) (Psi θ) hP0
    · intro B hB
      let g (z : ℝ × Ω) : ENNReal := (Z ⁻¹' B).indicator 1 z
      rw [Measure.map_apply hZ hB, ← lintegral_indicator_one (hZ hB)]
      change (∫⁻ z, g z ∂Q) = _
      have hg : Measurable g := measurable_const.indicator (hZ hB)
      rw [show Q = V.prod P from rfl, lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro t
      change (∫⁻ y, g (t,y) ∂P) = P ((X t.toNNReal) ⁻¹' B)
      rw [← lintegral_indicator_one ((hX.1 t.toNNReal) hB)]
      apply lintegral_congr_ae
      filter_upwards [hZX] with w hw
      by_cases hx : X t.toNNReal w ∈ B
      · have hz : (t,w) ∈ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_mem hz,Set.indicator_of_mem (show w ∈ X t.toNNReal ⁻¹' B from hx)]
        rfl
      · have hz : (t,w) ∉ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_notMem hz,Set.indicator_of_notMem (show w ∉ X t.toNNReal ⁻¹' B from hx)]

  have symmetricStableRateOneResolventFourierIntegrableV1
      (α c : ℝ) (hα : 1 < α) (hc : 0 < c) :
      Integrable (fun θ : ℝ => ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re) volume := by
    let f (θ : ℝ) := (1+c*|θ|^α)⁻¹
    have he (θ : ℝ) : ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re = f θ := by
      dsimp [f]
      rw [one_div,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv,Complex.ofReal_re]
    simp_rw [he]
    have hpos (θ : ℝ) : 0 < 1+c*|θ|^α :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)))
    have hcont : Continuous f := by
      apply Continuous.inv₀
      · have hh : Continuous (fun θ : ℝ => |θ|^α) :=
          continuous_abs.rpow_const (fun θ => Or.inr (by linarith))
        exact continuous_const.add (continuous_const.mul hh)
      · exact fun θ => (hpos θ).ne'
    have htail : IntegrableOn f (Ioi (1:ℝ)) volume := by
      have hb : IntegrableOn (fun θ : ℝ => c⁻¹ * θ ^ (-α)) (Ioi (1:ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul _
      refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
      change 1 < θ at hθ
      have ht : 0 < θ := zero_lt_one.trans hθ
      have hp : 0 < c*θ^α := mul_pos hc (Real.rpow_pos_of_pos ht _)
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos θ).le)]
      change (1+c*|θ|^α)⁻¹ ≤ c⁻¹ * θ^(-α)
      rw [abs_of_pos ht,Real.rpow_neg ht.le,← mul_inv]
      exact inv_anti₀ hp (le_add_of_nonneg_left zero_le_one)
    have hneg' : IntegrableOn (f ∘ Neg.neg) ((Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ)) volume :=
      (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
        (Homeomorph.neg ℝ).measurableEmbedding).2 htail
    have hneg : IntegrableOn f (Iio (-1:ℝ)) volume := by
      have hset : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ) = Iio (-1:ℝ) := by
        apply Set.ext; intro θ
        change 1 < -θ ↔ θ < -1
        constructor <;> intro h <;> linarith
      have hfeq : (f ∘ Neg.neg) = f := by funext θ; simp [f]
      simpa only [hset,hfeq] using hneg'
    have hi : IntegrableOn f (Icc (-1:ℝ) 1) volume :=
      hcont.continuousOn.integrableOn_compact isCompact_Icc
    have hu : Iio (-1:ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
      apply eq_univ_of_forall
      intro θ
      rcases lt_trichotomy θ (-1) with h|h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by simp [h]))
      · by_cases ht : θ ≤ 1
        · exact Or.inl (Or.inr ⟨h.le,ht⟩)
        · exact Or.inr (lt_of_not_ge ht)
    rw [← integrableOn_univ,← hu]
    exact (hneg.union hi).union htail

  have localDyadicMassPositiveLowerBoundsForcePositiveDiscountV1
      (M : Measure ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
      (hrange : ∀ n : ℕ, ENNReal.ofReal ((2:ℝ)^n) * M (Icc (-(((2:ℝ)^n)⁻¹)) (((2:ℝ)^n)⁻¹)) ≤ C)
      (x : ℝ) (G : ℕ → ℝ≥0∞) (L : ℝ≥0∞) (hL : Tendsto G atTop (𝓝 L))
      (hcompare : ∀ n : ℕ, let r := ((2:ℝ)^(n+1))⁻¹
        M (Icc (x-r) (x+r)) ≤ G n * M (Icc (-(2*r)) (2*r)))
      (δ : ℝ) (hδ : 0 < δ)
      (hmass : ∀ᶠ n : ℕ in atTop, let r := ((2:ℝ)^(n+1))⁻¹
        ENNReal.ofReal δ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) * M (Icc (x-r) (x+r))) :
      0 < L := by
    let r (n : ℕ) : ℝ := ((2:ℝ)^(n+1))⁻¹
    have he (n : ℕ) : 2 * r n = ((2:ℝ)^n)⁻¹ := by
      dsimp [r]
      rw [pow_succ]
      have hp : (2:ℝ)^n ≠ 0 := by positivity
      field_simp [hp] <;> ring
    have hd (n : ℕ) : ENNReal.ofReal ((2:ℝ)^(n+1)) = 2 * ENNReal.ofReal ((2:ℝ)^n) := by
      rw [pow_succ,mul_comm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hb : ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ (2*C)*G n := by
      filter_upwards [hmass] with n hn
      change ENNReal.ofReal δ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) * M (Icc (x-r n) (x+r n)) at hn
      have hc := hcompare n
      change M (Icc (x-r n) (x+r n)) ≤ G n * M (Icc (-(2*r n)) (2*r n)) at hc
      calc
        _ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) * M (Icc (x-r n) (x+r n)) := hn
        _ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) * (G n * M (Icc (-(2*r n)) (2*r n))) := by gcongr
        _ = (2 * (ENNReal.ofReal ((2:ℝ)^n) * M (Icc (-(((2:ℝ)^n)⁻¹)) (((2:ℝ)^n)⁻¹)))) * G n := by
          rw [hd,he]
          ac_rfl
        _ ≤ _ := by gcongr <;> exact hrange n
    have hfin : (2*C : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC
    have hlim : Tendsto (fun n => (2*C) * G n) atTop (𝓝 ((2*C)*L)) :=
      ENNReal.Tendsto.const_mul hL (Or.inr hfin)
    have hlim' : ENNReal.ofReal δ ≤ (2*C)*L := ge_of_tendsto hlim hb
    by_contra! H
    have hzero : L = 0 := nonpos_iff_eq_zero.mp H
    rw [hzero,mul_zero] at hlim'
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hδ)) hlim'

  have additiveSetConullNearOriginIsUniversalV1
      (C : Set ℝ) (hadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x+y ∈ C)
      (ε : ℝ) (hε : 0 < ε) (hC : ∀ᵐ x : ℝ ∂volume, x ∈ Ioo (-ε) ε → x ∈ C) :
      C = univ := by
    have hnear : Ioo (-ε) ε ⊆ C := by
      intro y hy
      let U := Ioo (-ε) ε ∩ (fun u : ℝ => y-u) ⁻¹' Ioo (-ε) ε
      have hU : IsOpen U := isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_const.sub continuous_id))
      have hmid : y/2 ∈ U := by
        change y/2 ∈ Ioo (-ε) ε ∧ y-y/2 ∈ Ioo (-ε) ε
        exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
      have hp : 0 < volume U := hU.measure_pos volume ⟨y/2,hmid⟩
      have hv : MeasurePreserving (fun u : ℝ => y-u) volume volume := by
        have h := (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg (volume : Measure ℝ))
        convert h using 1
        funext u; simp [Function.comp_def,sub_eq_add_neg]
      have ha : ∀ᵐ u : ℝ ∂volume, y-u ∈ Ioo (-ε) ε → y-u ∈ C :=
        hv.quasiMeasurePreserving.ae hC
      have hu : ∀ᵐ u ∂volume, u ∈ U → u ∈ C ∧ y-u ∈ C := by
        filter_upwards [hC,ha] with u h1 h2 h
        exact ⟨h1 h.1,h2 h.2⟩
      have hu' : ∀ᵐ u ∂volume.restrict U, u ∈ C ∧ y-u ∈ C := by
        filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem hU.measurableSet] with u he hm
        exact he hm
      have hne : volume.restrict U ≠ 0 := by
        intro hz
        have he : (volume.restrict U) univ = 0 := by simp [hz]
        rw [Measure.restrict_apply_univ] at he
        exact hp.ne' he
      letI : NeZero (volume.restrict U) := ⟨hne⟩
      obtain ⟨u,hu1,hu2⟩ := hu'.exists
      have h := hadd hu1 hu2
      rwa [show u+(y-u)=y by ring] at h
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (|x|/ε)
    have hnpos : 0 < (n:ℝ) := (div_nonneg (abs_nonneg x) hε.le).trans_lt hn
    have hstep : x / (n:ℝ) ∈ Ioo (-ε) ε := by
      have hp := (div_lt_iff₀ hε).mp hn
      have hf : |x / (n:ℝ)| < ε := by
        rw [abs_div,abs_of_pos hnpos]
        exact (div_lt_iff₀ hnpos).mpr (by linarith [mul_comm (n:ℝ) ε])
      exact abs_lt.mp hf
    have hzero : (0:ℝ) ∈ C := hnear ⟨by linarith,hε⟩
    have hmul (m : ℕ) : (m:ℝ) * (x / (n:ℝ)) ∈ C := by
      induction m with
      | zero => simpa using hzero
      | succ m ih =>
        rw [Nat.cast_succ,add_mul,one_mul]
        exact hadd ih (hnear hstep)
    convert hmul n using 1
    field_simp [hnpos.ne'] <;> ring

  have hΨ' (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Ψ θ) := by
    simpa only [Complex.ofReal_mul,mul_assoc] using hΨ t θ
  obtain ⟨M,hMp,hMchar,hM⟩ := unitExponentialObservationCharacteristicLawV2 P X Ψ hX hΨ'
  letI : IsProbabilityMeasure M := hMp
  have hchar (θ : ℝ) : charFun M θ = (((1+c*|θ|^α)⁻¹ : ℝ) : ℂ) := by
    rw [hMchar,hStable,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  have hcharR (θ : ℝ) : (charFun M θ).re = (1+c*|θ|^α)⁻¹ := by
    rw [hchar,Complex.ofReal_re]
  have hnonneg (θ : ℝ) : 0 ≤ (charFun M θ).re := by
    rw [hcharR]
    exact inv_nonneg.mpr (by positivity)
  have hInt : Integrable (fun θ : ℝ => (charFun M θ).re) volume := by
    simpa only [hMchar,hStable,one_div] using symmetricStableRateOneResolventFourierIntegrableV1 α c hα₁ hc
  obtain ⟨C,hC,hbound⟩ :=
    (nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1 M hnonneg).mp hInt
  have hbound' (n : ℕ) :
      ENNReal.ofReal ((2:ℝ)^n) * M (Icc (-(((2:ℝ)^n)⁻¹)) (((2:ℝ)^n)⁻¹)) ≤ C := by
    have he : Icc (-(((2:ℝ)^n)⁻¹)) (((2:ℝ)^n)⁻¹) = {x : ℝ | |x| ≤ (((2:ℝ)^n)⁻¹)} := by
      apply Set.ext
      intro x
      exact abs_le.symm
    rw [he]
    exact hbound n
  obtain ⟨h,G,hh,hHit,hGm,hG1,hGl,hLower,hUpper⟩ :=
    unitResolventDiscountedPointAndIntervalEntranceBoundsV1 P X hX M hM
  have hupper : ∀ᵐ x ∂volume, ∀ n : ℕ, let r := ((2:ℝ)^(n+1))⁻¹
      M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r)) := by
    rw [ae_all_iff]
    exact hUpper
  obtain ⟨ε,hε,hMass⟩ := symmetricStableRateOneLocalMassPositiveNearZeroV1 M α c hα₁ hc hchar
  let S := {x : ℝ | 0 < P {w : Ω | ∃ t : NNReal, 0 < t ∧ X t w = x}}
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Ioo (-ε) ε → x ∈ S := by
    filter_upwards [hupper] with x hx hmem
    obtain ⟨δ,hδ,hmass⟩ := hMass x hmem
    exact (hHit x).mp (localDyadicMassPositiveLowerBoundsForcePositiveDiscountV1
      M C hC hbound' x (fun n => G n x) (h x) (hGl x) hx δ hδ hmass)
  have hS : S = univ := additiveSetConullNearOriginIsUniversalV1 S
    (fun {x y} hx hy => realSourcePositivePointHittingLocusAdditiveV1 P X hX x y hx hy) ε hε hae
  intro x
  change x ∈ S
  rw [hS]
  exact trivial
