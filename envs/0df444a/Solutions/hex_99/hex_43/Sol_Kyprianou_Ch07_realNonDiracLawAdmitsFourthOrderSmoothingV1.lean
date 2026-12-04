-- Prove2me | solution 1 for Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:21:04.896659+00:00
-- url     : https://prove2.me/submissions/7e11059c-931f-44fe-b16f-6f1e0149edee

import Theorems.hex_8c.hex_94.Thm_Kyprianou_Ch07_clippedNonDiracProbabilityHasPositiveVarianceV1
import Theorems.hex_1d.hex_7e.Thm_Kyprianou_Ch07_centeredMomentsAdmitBoundedSpreadLawV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : ∀ x : ℝ, M ≠ Measure.dirac x) :
    ∃ N : Measure ℝ, IsProbabilityMeasure N ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, |θ| ≤ 1 → ‖charFun M θ-charFun N θ‖ ≤ C*θ^4)
      ∧ ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ θ : ℝ, η ≤ |θ| → ‖charFun N θ‖ ≤ q := by
  have realCharacteristicOfTranslationV1 (P : Measure ℝ) (a θ : ℝ) :
      charFun (P.map (fun x : ℝ => a+x)) θ =
        Complex.exp ((θ:ℂ)*(a:ℂ)*Complex.I)*charFun P θ := by
    simp only [charFun_apply_real]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have he : ∀ x : ℝ,
        Complex.exp ((θ:ℂ)*((a+x:ℝ):ℂ)*Complex.I) =
          Complex.exp ((θ:ℂ)*(a:ℂ)*Complex.I)*Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) := by
      intro x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [he,integral_const_mul]
  have boundedMomentMatchBoundsCharacteristicFourthOrderV1
      (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (B : ℝ) (hB : 0 ≤ B)
      (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (hν : ∀ᵐ x ∂ν, |x| ≤ B)
      (hm : ∀ j : ℕ, j < 4 → (∫ x, (x:ℂ)^j ∂μ) = ∫ x, (x:ℂ)^j ∂ν)
      (θ : ℝ) (hθ : |θ| ≤ 1) :
      ‖charFun μ θ-charFun ν θ‖ ≤ (2*B^4*Real.exp B)*θ^4 := by
    let z (x : ℝ) : ℂ := (θ:ℂ)*(x:ℂ)*Complex.I
    let e (x : ℝ) := Complex.exp (z x)
    let p (x : ℝ) := ∑ j ∈ Finset.range 4, (z x)^j / (j.factorial:ℂ)
    let c := B^4*Real.exp B*θ^4
    have heM : Measurable e := by dsimp [e,z]; fun_prop
    have hpM : Measurable p := by dsimp [p,z]; fun_prop
    have hzc (x : ℝ) : ‖z x‖ = |θ| * |x| := by
      simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hpI (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, |x| ≤ B)
        (j : ℕ) : Integrable (fun x : ℝ => (x:ℂ)^j) κ := by
      apply (integrable_const (μ := κ) (B^j)).mono'
      · exact (by fun_prop : Measurable (fun x : ℝ => (x:ℂ)^j)).aestronglyMeasurable
      · filter_upwards [hκ] with x hx
        rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have heI (κ : Measure ℝ) [IsProbabilityMeasure κ] : Integrable e κ := by
      apply (integrable_const (μ := κ) (1:ℝ)).mono' heM.aestronglyMeasurable
      exact Eventually.of_forall fun x => by simp [e,z,Complex.norm_exp]
    have hcoeff (x : ℝ) (j : ℕ) :
        (z x)^j / (j.factorial:ℂ) =
        (((θ:ℂ)*Complex.I)^j / (j.factorial:ℂ)) * (x:ℂ)^j := by
      rw [show z x = ((θ:ℂ)*Complex.I)*(x:ℂ) from by dsimp [z]; ring,mul_pow]
      ring
    have hpolyInt (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, |x| ≤ B) :
        Integrable p κ := by
      apply integrable_finset_sum
      intro j hj
      simpa only [hcoeff] using (hpI κ hκ j).const_mul (((θ:ℂ)*Complex.I)^j / (j.factorial:ℂ))
    have hpoly : (∫ x, p x ∂μ) = ∫ x, p x ∂ν := by
      simp only [p,hcoeff]
      rw [integral_finset_sum _ (fun j _ => (hpI μ hμ j).const_mul _),
        integral_finset_sum _ (fun j _ => (hpI ν hν j).const_mul _)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [integral_const_mul,hm j (Finset.mem_range.mp hj)]
    have hrem (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, |x| ≤ B) :
        ‖∫ x, (e x-p x) ∂κ‖ ≤ c := by
      have hpt : ∀ᵐ x ∂κ, ‖e x-p x‖ ≤ c := by
        filter_upwards [hκ] with x hx
        have hzB : ‖z x‖ ≤ B := by
          rw [hzc]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ).trans hx
        have hzT : ‖z x‖ ≤ |θ| *B := by
          rw [hzc]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        calc
          _ ≤ ‖z x‖^4 * Real.exp ‖z x‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp _ _
          _ ≤ (|θ| *B)^4 * Real.exp B := mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg _) hzT 4)
            (Real.exp_le_exp.mpr hzB) (Real.exp_nonneg _) (by positivity)
          _ = c := by
            have ht : |θ|^4 = θ^4 := by
              calc
                _ = ((|θ|)^2)^2 := by ring
                _ = _ := by rw [sq_abs]; ring
            simp only [c,mul_pow,ht]
            ring
      simpa [Measure.real] using (norm_integral_le_of_norm_le_const hpt)
    rw [charFun_apply_real,charFun_apply_real]
    change ‖(∫ x, e x ∂μ)-(∫ x, e x ∂ν)‖ ≤ _
    have hs : (∫ x, e x ∂μ)-(∫ x, e x ∂ν) =
        (∫ x, e x-p x ∂μ) - (∫ x, e x-p x ∂ν) := by
      rw [integral_sub (heI μ) (hpolyInt μ hμ),integral_sub (heI ν) (hpolyInt ν hν),hpoly]
      ring
    rw [hs]
    calc
      _ ≤ ‖∫ x, e x-p x ∂μ‖+‖∫ x, e x-p x ∂ν‖ := norm_sub_le _ _
      _ ≤ c+c := add_le_add (hrem μ hμ) (hrem ν hν)
      _ = _ := by dsimp [c]; ring
  have replaceProbabilityRestrictionTransfersSpectralPropertiesV1
      (M Q : Measure ℝ) [IsProbabilityMeasure M] [IsProbabilityMeasure Q]
      (S : Set ℝ) (hS : MeasurableSet S) (hS0 : 0 < M S)
      (C : ℝ) (hC : 0 ≤ C)
      (hClose : ∀ θ : ℝ, |θ| ≤ 1 →
        ‖charFun ((M S)⁻¹ • M.restrict S) θ-charFun Q θ‖ ≤ C*θ^4)
      (hGap : ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ θ : ℝ, η ≤ |θ| → ‖charFun Q θ‖ ≤ q) :
      ∃ N : Measure ℝ, IsProbabilityMeasure N ∧
        (∃ D : ℝ, 0 ≤ D ∧ ∀ θ : ℝ, |θ| ≤ 1 → ‖charFun M θ-charFun N θ‖ ≤ D*θ^4)
        ∧ ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ θ : ℝ, η ≤ |θ| → ‖charFun N θ‖ ≤ q := by
    let R := M.restrict Sᶜ
    let U := (M S)⁻¹ • M.restrict S
    let N := R+(M S) • Q
    let p := (M S).toReal
    have hp : 0 < p := ENNReal.toReal_pos hS0.ne' (measure_ne_top _ _)
    have hmass : M Sᶜ + M S = 1 := by rw [add_comm,measure_add_measure_compl hS,measure_univ]
    have hR : R.real univ = 1-p := by
      have h := congrArg ENNReal.toReal hmass
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      norm_num at h
      simp only [R,Measure.real,Measure.restrict_apply_univ,p]
      linarith
    have hp1 : p ≤ 1 := by
      have hp' : 0 ≤ R.real univ := ENNReal.toReal_nonneg
      linarith
    have hN : IsProbabilityMeasure N := by
      constructor
      simp only [N,Measure.add_apply,Measure.smul_apply,R,Measure.restrict_apply_univ,
        measure_univ,smul_eq_mul,mul_one,hmass]
    have hU0 : (M S)⁻¹ ≠ ⊤ := by simp [hS0.ne']
    have hUfin : IsFiniteMeasure U := ⟨by simp [U,Measure.smul_apply,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hS0.ne' (measure_ne_top _ _)]⟩
    letI : IsFiniteMeasure U := hUfin
    have hM : M = R + (M S) • U := by
      have hRestrict : (M S) • U = M.restrict S := by
        dsimp only [U]
        rw [smul_smul,ENNReal.mul_inv_cancel hS0.ne' (measure_ne_top _ _),one_smul]
      rw [hRestrict,add_comm,Measure.restrict_add_restrict_compl hS]
    have hChar (D : Measure ℝ) [IsFiniteMeasure D] (θ : ℝ) :
        charFun (R+(M S) • D) θ = charFun R θ + (p:ℂ)*charFun D θ := by
      let f (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
      have hf (V : Measure ℝ) [IsFiniteMeasure V] : Integrable f V := by
        apply (integrable_const (μ := V) (1:ℝ)).mono' (by dsimp [f]; fun_prop)
        exact Eventually.of_forall fun _ => by simp [f,Complex.norm_exp]
      simp only [charFun_apply_real]
      change (∫ x, f x ∂(R+(M S) • D)) = _
      rw [integral_add_measure (hf R) ((hf D).smul_measure (measure_ne_top _ _)),integral_smul_measure,
        Complex.real_smul] <;> rfl
    refine ⟨N,hN,⟨p*C,mul_nonneg hp.le hC,?_⟩,?_⟩
    · intro θ hθ
      have he : charFun M θ = _ := (congrArg (fun D => charFun D θ) hM).trans (hChar U θ)
      rw [he,show charFun N θ = _ from hChar Q θ]
      rw [show charFun R θ + (p:ℂ)*charFun U θ -
          (charFun R θ+(p:ℂ)*charFun Q θ) = (p:ℂ)*(charFun U θ-charFun Q θ) by ring,
            norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
      exact (mul_le_mul_of_nonneg_left (hClose θ hθ) hp.le).trans_eq (by ring)
    intro η hη
    obtain ⟨q,hq0,hq1,hq⟩ := hGap η hη
    refine ⟨(1-p)+p*q,by positivity,by nlinarith [mul_pos hp (sub_pos.mpr hq1)],?_⟩
    intro θ hθ
    rw [show charFun N θ = _ from hChar Q θ]
    calc
      _ ≤ ‖charFun R θ‖+‖(p:ℂ)*charFun Q θ‖ := norm_add_le _ _
      _ = ‖charFun R θ‖+p*‖charFun Q θ‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
      _ ≤ _ := add_le_add ((norm_charFun_le θ).trans_eq hR) (mul_le_mul_of_nonneg_left (hq θ hθ) hp.le)
  obtain ⟨R,hR,hMass,hP,hPae,hVar⟩ := Kyprianou.Ch07.clippedNonDiracProbabilityHasPositiveVarianceV1 M hM
  let S := Ioo (-R) R
  let P := (M S)⁻¹ • M.restrict S
  letI : IsProbabilityMeasure P := hP
  let m := ∫ x, x ∂P
  let v := ∫ x, (x-m)^2 ∂P
  let s := ∫ x, (x-m)^3 ∂P
  let Y := P.map (fun x : ℝ => x-m)
  have hYmap : Measurable (fun x : ℝ => x-m) := measurable_id.sub_const _
  have hY : IsProbabilityMeasure Y := by
    constructor
    dsimp only [Y]; rw [Measure.map_apply hYmap MeasurableSet.univ,Set.preimage_univ,measure_univ]
  letI : IsProbabilityMeasure Y := hY
  have hYae : ∀ᵐ x ∂Y, |x| ≤ R+|m| := by
    dsimp only [Y]
    apply (ae_map_iff hYmap.aemeasurable
      (show MeasurableSet {x : ℝ | |x| ≤ R+|m|} from measurableSet_le continuous_abs.measurable measurable_const)).2
    filter_upwards [hPae] with x hx
    exact (abs_sub _ _).trans (add_le_add hx le_rfl)
  have hYMom (j : ℕ) : (∫ x, x^j ∂Y) = ∫ x, (x-m)^j ∂P := by
    dsimp only [Y]
    exact integral_map hYmap.aemeasurable (by fun_prop)
  have hPInt : Integrable (fun x : ℝ => x) P := by
    apply (integrable_const (μ := P) R).mono' measurable_id.aestronglyMeasurable
    exact hPae.mono fun x hx => by simpa only [Real.norm_eq_abs,id_eq] using hx
  have hY1 : (∫ x, x ∂Y) = 0 := by
    rw [show (∫ x, x ∂Y) = ∫ x, (x-m) ∂P by simpa only [pow_one] using hYMom 1,
      integral_sub hPInt (integrable_const _)]
    simp [m]
  have hY2 : (∫ x, x^2 ∂Y)=v := hYMom 2
  have hY3 : (∫ x, x^3 ∂Y)=s := hYMom 3
  obtain ⟨Q,hQ,⟨D,hD,hQae⟩,hQ1,hQ2,hQ3,hQGap⟩ := Kyprianou.Ch07.centeredMomentsAdmitBoundedSpreadLawV1 v s hVar
  letI : IsProbabilityMeasure Q := hQ
  have hEqR (j : ℕ) (hj : j < 4) : (∫ x, x^j ∂Y) = ∫ x, x^j ∂Q := by
    interval_cases j
    · simp
    · simpa only [pow_one,hY1,hQ1]
    · rw [hY2,hQ2]
    · rw [hY3,hQ3]
  have hEq (j : ℕ) (hj : j < 4) : (∫ x, (x:ℂ)^j ∂Y) = ∫ x, (x:ℂ)^j ∂Q := by
    simp only [← Complex.ofReal_pow,integral_complex_ofReal,hEqR j hj]
  let L := max (R+|m|) D
  have hL : 0 ≤ L := hD.trans (le_max_right _ _)
  let C := 2*L^4*Real.exp L
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hMatches (θ : ℝ) (hθ : |θ| ≤ 1) :
      ‖charFun Y θ-charFun Q θ‖ ≤ C*θ^4 :=
    boundedMomentMatchBoundsCharacteristicFourthOrderV1 Y Q L hL
      (hYae.mono fun _ h => h.trans (le_max_left _ _)) (hQae.mono fun _ h => h.trans (le_max_right _ _))
      hEq θ hθ
  let Q' := Q.map (fun x : ℝ => m+x)
  have hTr : Measurable (fun x : ℝ => m+x) := measurable_const.add measurable_id
  have hQ' : IsProbabilityMeasure Q' := by
    constructor
    dsimp only [Q']; rw [Measure.map_apply hTr MeasurableSet.univ,Set.preimage_univ,measure_univ]
  letI : IsProbabilityMeasure Q' := hQ'
  have hY' : Y.map (fun x : ℝ => m+x) = P := by
    dsimp only [Y]; rw [Measure.map_map hTr hYmap]
    have hId : ((fun x : ℝ => m+x) ∘ (fun x : ℝ => x-m)) = id := by
      funext x; simp only [Function.comp_apply,id_eq]; ring
    rw [hId,Measure.map_id]
  have hShift (θ : ℝ) (hθ : |θ| ≤ 1) :
      ‖charFun P θ-charFun Q' θ‖ ≤ C*θ^4 := by
    rw [← hY',show Q' = Q.map (fun x : ℝ => m+x) from rfl,
      realCharacteristicOfTranslationV1,realCharacteristicOfTranslationV1,← mul_sub,norm_mul]
    simpa [Complex.norm_exp] using hMatches θ hθ
  have hShiftGap (η : ℝ) (hη : 0 < η) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ θ : ℝ, η ≤ |θ| → ‖charFun Q' θ‖ ≤ q := by
    obtain ⟨q,hq,hq1,hQ⟩ := hQGap η hη
    refine ⟨q,hq,hq1,fun θ hθ => ?_⟩
    rw [show Q' = Q.map (fun x : ℝ => m+x) from rfl,realCharacteristicOfTranslationV1,norm_mul]
    simpa [Complex.norm_exp] using hQ θ hθ
  exact replaceProbabilityRestrictionTransfersSpectralPropertiesV1 M Q' S measurableSet_Ioo hMass
    C hC hShift hShiftGap
