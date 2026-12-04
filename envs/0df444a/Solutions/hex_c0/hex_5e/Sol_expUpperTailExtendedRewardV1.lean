-- Prove2me | solution 1 for expUpperTailExtendedRewardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:19:24.959558+00:00
-- url     : https://prove2.me/submissions/1ffd2fe1-640e-4003-838b-4718cb87a9ad

import Theorems.hex_c6.hex_83.Thm_AvramDividend_Classical_avram_a06_finite_real_measures_eq_of_Ioi
import Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (V : Omega → ENNReal) (hV : Measurable V)
    (phi : ℝ) (hphi : 0 ≤ phi)
    (hTail : ∀ x : ℝ, 0 ≤ x → P.real {w | ENNReal.ofReal x < V w} = Real.exp (-phi*x)) :
    (phi = 0 → ∀ᵐ w ∂P, V w = ⊤) ∧
    (0 < phi → (∀ᵐ w ∂P, V w ≠ ⊤) ∧ ∀ beta : ℝ, 0 < beta →
       (∫ w, (if V w = ⊤ then 0 else Real.exp (-beta * (V w).toReal)) ∂P) =
         phi / (beta + phi)) := by
  let T (x : ℝ) : Set Omega := {w | ENNReal.ofReal x < V w}
  have hTm (x : ℝ) : MeasurableSet (T x) := measurableSet_lt measurable_const hV
  constructor
  · intro hp
    have hae (n : ℕ) : ∀ᵐ w ∂P, w ∈ T n := by
      apply (mem_ae_iff_prob_eq_one (hTm n)).mpr
      have ht : P.real (T n) = 1 := by
        have h := hTail (n:ℝ) (by positivity)
        simpa only [T,hp,neg_zero,zero_mul,Real.exp_zero] using h
      have he := congrArg ENNReal.ofReal ht
      simpa only [ofReal_measureReal (measure_ne_top P _),ENNReal.ofReal_one] using he
    filter_upwards [ae_all_iff.mpr hae] with w hw
    by_contra! hf
    obtain ⟨n,hn⟩ := exists_nat_ge (V w).toReal
    have h : V w ≤ ENNReal.ofReal (n:ℝ) := by
      rw [← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hn
    exact (not_lt_of_ge h) (hw n)
  · intro hp
    have hfin : ∀ᵐ w ∂P, V w ≠ ⊤ := by
      apply ae_iff.mpr
      push Not
      let B : Set Omega := {w | V w = ⊤}
      change P B = 0
      by_contra! hn
      let r := P.real B
      have hr : 0 < r := ENNReal.toReal_pos hn (measure_ne_top P _)
      have h1 : r ≤ 1 := by
        calc
          r ≤ (P univ).toReal := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (subset_univ B))
          _ = 1 := by simp
      let t := (1 - Real.log r)/phi
      have ht : 0 ≤ t := div_nonneg (by linarith [Real.log_nonpos hr.le h1]) hp.le
      have hb : r ≤ P.real (T t) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (fun w hw => by
          change V w = ⊤ at hw
          change ENNReal.ofReal t < V w
          rw [hw]
          exact ENNReal.ofReal_lt_top))
      have he : -phi*t = Real.log r - 1 := by
        dsimp [t]
        field_simp
        <;> ring
      have hl : P.real (T t) < r := by
        rw [show P.real (T t) = Real.exp (-phi*t) from hTail t ht,he]
        calc
          Real.exp (Real.log r - 1) < Real.exp (Real.log r) :=
            Real.exp_lt_exp.mpr (by linarith)
          _ = r := Real.exp_log hr
      exact (not_lt_of_ge hb) hl
    refine ⟨hfin,?_⟩
    intro beta hb
    let f : Omega → ℝ := fun w => (V w).toReal
    have hm : Measurable f := hV.ennreal_toReal
    let D := Measure.map f P
    let _ : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hm.aemeasurable
    let _ : IsProbabilityMeasure (expMeasure phi) := isProbabilityMeasure_expMeasure hp
    have hD : D = expMeasure phi := by
      apply AvramDividend.Classical.avram_a06_finite_real_measures_eq_of_Ioi
      · simp
      · intro x
        rw [← ofReal_measureReal (measure_ne_top D (Ioi x)),
          ← ofReal_measureReal (measure_ne_top (expMeasure phi) (Ioi x))]
        congr 1
        have hExp : (expMeasure phi).real (Ioi x) =
            1 - (if 0 ≤ x then 1-Real.exp (-(phi*x)) else 0) := by
          rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
            ← cdf_eq_real,cdf_expMeasure_eq hp]
        rw [hExp,show D.real (Ioi x) = P.real (f ⁻¹' Ioi x) from by
          unfold Measure.real
          rw [show D = Measure.map f P from rfl,Measure.map_apply hm measurableSet_Ioi]]
        by_cases hx : 0 ≤ x
        · rw [if_pos hx,show P.real (f ⁻¹' Ioi x) = P.real (T x) from by
            apply congrArg ENNReal.toReal
            apply measure_congr
            filter_upwards [hfin] with w hf
            apply propext
            change x < (V w).toReal ↔ ENNReal.ofReal x < V w
            calc
              x < (V w).toReal ↔ ENNReal.ofReal x < ENNReal.ofReal (V w).toReal :=
                (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).symm
              _ ↔ _ := by rw [ENNReal.ofReal_toReal hf]]
          rw [show P.real (T x) = _ from hTail x hx, sub_sub_cancel,neg_mul]
        · have hs : f ⁻¹' Ioi x = univ := by
            apply eq_univ_of_forall
            intro w
            exact (lt_of_not_ge hx).trans_le ENNReal.toReal_nonneg
          rw [if_neg hx,hs,probReal_univ,sub_zero]
    have hi : (∫ w, (if V w = ⊤ then 0 else Real.exp (-beta * (V w).toReal)) ∂P) =
        ∫ w, Real.exp (-beta*f w) ∂P := by
      apply integral_congr_ae
      filter_upwards [hfin] with w hw
      simp [hw,f]
    rw [hi,← integral_map hm.aemeasurable (show AEStronglyMeasurable (fun y : ℝ => Real.exp (-beta*y)) D from by fun_prop)]
    change (∫ y : ℝ, Real.exp (-beta*y) ∂D) = _
    rw [hD]
    change mgf id (gammaMeasure 1 phi) (-beta) = _
    rw [(Kyprianou.Ch06.gammaRealMomentGeneratingFunction 1 phi (by norm_num) hp
      (-beta) (by linarith)).2,Real.rpow_one,sub_neg_eq_add,add_comm phi beta]
