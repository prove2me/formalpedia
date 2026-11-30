-- Prove2me | solution 1 for Kyprianou.Ch06.observableVersionOfVanishingMeanSquareError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:39:21.541197+00:00
-- url     : https://prove2.me/submissions/ffd77506-f7b3-4191-b517-50fff0ec9150

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Observable approximants converging to an almost sure reward limit in mean
square admit an observable version of that limit. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (_hG : G ≤ m)
    (f Y : ℕ → Omega → ℝ) (g : Omega → ℝ)
    (hf : ∀ n, @Measurable Omega ℝ G inferInstance (f n))
    (hY : ∀ n, @AEStronglyMeasurable Omega ℝ _ m m (Y n) P)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (nhds (g w)))
    (hSq : ∀ n, Integrable (fun w => (f n w - Y n w)^2) P)
    (hVar : Tendsto (fun n => ∫ w, (f n w-Y n w)^2 ∂P) atTop (nhds 0)) :
    ∃ g' : Omega → ℝ, @Measurable Omega ℝ G inferInstance g' ∧ g' =ᵐ[P] g := by
  have hYlim : TendstoInMeasure P Y atTop g := tendstoInMeasure_of_tendsto_ae hY hlim
  have hlimY := tendstoInMeasure_iff_measureReal_norm.mp hYlim
  have hF : TendstoInMeasure P f atTop g := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro eps heps
    let a := eps/2
    have ha : 0 < a := by dsimp [a]; positivity
    have ha2 : 0 < a^2 := by positivity
    let A (n : ℕ) := {w | a ≤ ‖f n w-Y n w‖}
    let B (n : ℕ) := {w | a ≤ ‖Y n w-g w‖}
    let C (n : ℕ) := {w | eps ≤ ‖f n w-g w‖}
    have hC (n : ℕ) : C n ⊆ A n ∪ B n := by
      intro w hw
      by_contra! hn
      change eps ≤ ‖f n w-g w‖ at hw
      rw [Real.norm_eq_abs] at hw
      have hn' : ¬ (a ≤ |f n w-Y n w| ∨ a ≤ |Y n w-g w|) := by
        simpa [A,B,Real.norm_eq_abs] using hn
      have htri := abs_sub_le (f n w) (Y n w) (g w)
      push Not at hn'
      dsimp [a] at hn'
      linarith [hn'.1,hn'.2]
    have hcheb (n : ℕ) : P.real (A n) ≤ (∫ w, (f n w-Y n w)^2 ∂P)/(a^2) := by
      let J (w : Omega) := ENNReal.ofReal ((f n w-Y n w)^2)
      have hJ : AEMeasurable J P := (hSq n).aemeasurable.ennreal_ofReal
      have hfin : (∫⁻ w, J w ∂P) < ⊤ := by
        have h := (hSq n).2
        change (∫⁻ w, ‖(f n w-Y n w)^2‖ₑ ∂P) < ⊤ at h
        have he : (∫⁻ w, J w ∂P) = ∫⁻ w, ‖(f n w-Y n w)^2‖ₑ ∂P := by
          apply lintegral_congr
          intro w
          rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (f n w-Y n w))]
        rw [he]
        exact h
      have hsub : A n ⊆ {w | ENNReal.ofReal (a^2) ≤ J w} := by
        intro w hw
        change a ≤ ‖f n w-Y n w‖ at hw
        rw [Real.norm_eq_abs] at hw
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_abs (f n w-Y n w),mul_nonneg (sub_nonneg.mpr hw)
          (add_nonneg ha.le (abs_nonneg (f n w-Y n w)))]
      have hm := (measure_mono hsub).trans (meas_ge_le_lintegral_div hJ
        (ne_of_gt (ENNReal.ofReal_pos.mpr ha2)) ENNReal.ofReal_ne_top)
      have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.div_lt_top hfin.ne
        (ne_of_gt (ENNReal.ofReal_pos.mpr ha2)))) hm
      rw [ENNReal.toReal_div,ENNReal.toReal_ofReal ha2.le] at h
      have hi := integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun w => sq_nonneg (f n w-Y n w)) (hSq n).aestronglyMeasurable
      exact h.trans_eq (congrArg (fun x : ℝ => x/a^2) hi.symm)
    have hA : Tendsto (fun n => P.real (A n)) atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hVar.div_const (a^2))
      · intro n; exact ENNReal.toReal_nonneg
      · exact hcheb
    have hB : Tendsto (fun n => P.real (B n)) atTop (nhds 0) := hlimY a ha
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => P.real (A n)+P.real (B n)) atTop (nhds 0) from by
        simpa using hA.add hB)
    · intro n; exact ENNReal.toReal_nonneg
    · intro n
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top P _,measure_ne_top P _⟩) ((measure_mono (hC n)).trans (measure_union_le _ _))
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h
      exact h
  obtain ⟨ns,_,hAE⟩ := hF.exists_seq_tendsto_ae
  let g' (w : Omega) := liminf (fun i => f (ns i) w) atTop
  refine ⟨g',Measurable.liminf (fun i => hf (ns i)),?_⟩
  filter_upwards [hAE] with w hw
  exact hw.liminf_eq
