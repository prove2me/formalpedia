-- Prove2me | solution 1 for NonstatNV.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T16:07:54.103171+00:00
-- url     : https://prove2.me/submissions/fd23d493-e123-43db-95c8-ba419c2955bf

import Definitions.hex_03.hex_5f.Def_NonstatNV_IsTailSubGaussian

open MeasureTheory ProbabilityTheory NonstatNV

namespace SolNonstatNVLemma3

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + (1 / 2) * u ^ 2 * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have h1 : ∀ x ∈ Set.Ici (0 : ℝ),
        0 ≤ 1 + x * Real.exp x + (1 / 2) * x ^ 2 * Real.exp x - Real.exp x := by
      have hmono : MonotoneOn
          (fun x : ℝ => 1 + x * Real.exp x + (1 / 2) * x ^ 2 * Real.exp x - Real.exp x)
          (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · fun_prop
        · intro x hx
          have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
          have h1' : HasDerivAt (fun y : ℝ => y * Real.exp y)
              (1 * Real.exp x + x * Real.exp x) x :=
            (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
          have h2' : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y ^ 2 * Real.exp y)
              (((1 / 2 : ℝ) * (2 * x ^ 1)) * Real.exp x + ((1 / 2 : ℝ) * x ^ 2) * Real.exp x) x :=
            (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp x))
          have h3' := ((hasDerivAt_const x (1 : ℝ)).add h1').add h2' |>.sub (Real.hasDerivAt_exp x)
          have hd : HasDerivAt
              (fun y : ℝ => 1 + y * Real.exp y + (1 / 2) * y ^ 2 * Real.exp y - Real.exp y)
              ((2 * x + (1 / 2) * x ^ 2) * Real.exp x) x :=
            h3'.congr_deriv (by ring)
          rw [hd.deriv]
          positivity
      intro x hx
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      simp at h0
      linarith
    have hmono2 : MonotoneOn
        (fun x : ℝ => 1 + x + (1 / 2) * x ^ 2 * Real.exp x - Real.exp x)
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
        have h2' : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y ^ 2 * Real.exp y)
            (((1 / 2 : ℝ) * (2 * x ^ 1)) * Real.exp x + ((1 / 2 : ℝ) * x ^ 2) * Real.exp x) x :=
          (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp x))
        have h3' := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add h2' |>.sub (Real.hasDerivAt_exp x)
        have hd : HasDerivAt
            (fun y : ℝ => 1 + y + (1 / 2) * y ^ 2 * Real.exp y - Real.exp y)
            (1 + x * Real.exp x + (1 / 2) * x ^ 2 * Real.exp x - Real.exp x) x :=
          h3'.congr_deriv (by ring)
        rw [hd.deriv]
        exact h1 x hx0
    have h0 := hmono2 (Set.mem_Ici.mpr le_rfl) hu hu
    simp at h0
    linarith
  · push Not at hu
    have hv : 0 ≤ -u := by linarith
    rw [abs_of_neg hu]
    have hmono : MonotoneOn
        (fun x : ℝ => 1 - x + (1 / 2) * x ^ 2 - Real.exp (-x))
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro x _
        have h1' : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
          (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        have h2' := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).sub h1'
        have hd : HasDerivAt
            (fun y : ℝ => 1 - y + (1 / 2) * y ^ 2 - Real.exp (-y))
            (-1 + x + Real.exp (-x)) x :=
          h2'.congr_deriv (by ring)
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-x)]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv hv
    simp at h0
    have hexp : 1 ≤ Real.exp (-u) := Real.one_le_exp hv
    have hsq : 0 ≤ (1 / 2 : ℝ) * u ^ 2 := by positivity
    nlinarith

private lemma sq_mul_exp_abs_le (s y : ℝ) (hs : |s| ≤ 1) :
    (1 / 2) * y ^ 2 * Real.exp |s * y| ≤ 3 * Real.exp 2 * Real.exp (y ^ 2 / 3) := by
  have h1 : |s * y| ≤ y ^ 2 / 6 + 2 := by
    rw [abs_mul]
    have hsy : |s| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hs (abs_nonneg y)
    have hq : |y| ≤ y ^ 2 / 6 + 2 := by
      have : 0 ≤ (|y| - 3) ^ 2 / 6 + 1 / 2 := by positivity
      nlinarith [sq_abs y]
    linarith
  have h2 : (1 / 2) * y ^ 2 ≤ 3 * Real.exp (y ^ 2 / 6) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 6)]
  have h3 : Real.exp |s * y| ≤ Real.exp (y ^ 2 / 6 + 2) := Real.exp_le_exp.mpr h1
  calc
    (1 / 2) * y ^ 2 * Real.exp |s * y|
        ≤ (3 * Real.exp (y ^ 2 / 6)) * Real.exp (y ^ 2 / 6 + 2) := by
          gcongr
    _ = 3 * Real.exp 2 * Real.exp (y ^ 2 / 3) := by
          rw [Real.exp_add]
          have hsq : Real.exp (y ^ 2 / 6) * Real.exp (y ^ 2 / 6) = Real.exp (y ^ 2 / 3) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            3 * Real.exp (y ^ 2 / 6) * (Real.exp (y ^ 2 / 6) * Real.exp 2)
                = 3 * Real.exp 2 * (Real.exp (y ^ 2 / 6) * Real.exp (y ^ 2 / 6)) := by ring
            _ = 3 * Real.exp 2 * Real.exp (y ^ 2 / 3) := by rw [hsq]

private lemma exp_mul_le_quad (s y : ℝ) :
    Real.exp (s * y) ≤ Real.exp (3 / 4 * s ^ 2) * Real.exp (y ^ 2 / 3) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (3 * s - 2 * y)]

private lemma abs_le_exp_sq_div_three (y : ℝ) :
    |y| ≤ Real.exp (y ^ 2 / 3) := by
  have h1 : |y| ≤ y ^ 2 / 3 + 1 := by
    nlinarith [sq_nonneg (|y| - 3 / 2), sq_abs y]
  linarith [Real.add_one_le_exp (y ^ 2 / 3)]

private lemma lintegral_exp_sq_div_three_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (htail : ∀ x : ℝ, 0 ≤ x → P {ω | x < |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / 3)) ∂P ≤ 2 := by
  have hsplit : (fun ω => ENNReal.ofReal (Real.exp (Y ω ^ 2 / 3))) =
      (fun ω => (1 : ENNReal) + ENNReal.ofReal (Real.exp (Y ω ^ 2 / 3) - 1)) := by
    ext ω
    have h0 : 0 ≤ Real.exp (Y ω ^ 2 / 3) - 1 := by
      have : 1 ≤ Real.exp (Y ω ^ 2 / 3) := Real.one_le_exp (by positivity)
      linarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h0]
    congr 1
    ring
  rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hftc : ∀ ω : Ω, Real.exp (Y ω ^ 2 / 3) - 1 =
      ∫ u in (0 : ℝ)..(Y ω ^ 2), (1 / 3 : ℝ) * Real.exp (u / 3) := by
    intro ω
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => Real.exp (u / 3))
      (f' := fun u : ℝ => (1 / 3 : ℝ) * Real.exp (u / 3))
      (a := (0 : ℝ)) (b := Y ω ^ 2)
      (fun x _ => by
        have hd := (Real.hasDerivAt_exp (x / 3)).comp x ((hasDerivAt_id x).div_const 3)
        exact hd.congr_deriv (by ring))
      ((by fun_prop : Continuous fun u : ℝ => (1 / 3 : ℝ) * Real.exp (u / 3)).intervalIntegrable _ _)
    simp [h.symm]
  have hlc : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / 3) - 1) ∂P =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        P {ω | u < Y ω ^ 2} * ENNReal.ofReal ((1 / 3) * Real.exp (u / 3)) ∂volume := by
    simp_rw [hftc]
    have h := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul
      (μ := P) (f := fun ω => Y ω ^ 2) (g := fun u : ℝ => (1 / 3 : ℝ) * Real.exp (u / 3))
      (ae_of_all _ fun ω => sq_nonneg _) (hY.pow_const 2).aemeasurable
      (fun x _ => (by fun_prop : Continuous fun u : ℝ => (1 / 3 : ℝ) * Real.exp (u / 3)).intervalIntegrable _ _)
      (ae_of_all _ fun x => by positivity)
    simp only [mul_comm] at h ⊢
    exact h
  rw [hlc]
  have hbound : ∫⁻ u in Set.Ioi (0 : ℝ),
        P {ω | u < Y ω ^ 2} * ENNReal.ofReal ((1 / 3) * Real.exp (u / 3)) ∂volume ≤
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((2 / 3) * Real.exp (-(2 / 3) * u)) ∂volume := by
    apply setLIntegral_mono_ae (by fun_prop)
    filter_upwards with u hu
    have hu0 : 0 < u := hu
    have hset : {ω | u < Y ω ^ 2} = {ω | Real.sqrt u < |Y ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [Real.sqrt_lt (le_of_lt hu0) (abs_nonneg _), sq_abs]
    rw [hset]
    have ht := htail (Real.sqrt u) (Real.sqrt_nonneg u)
    rw [Real.sq_sqrt (le_of_lt hu0)] at ht
    calc
      P {ω | Real.sqrt u < |Y ω|} * ENNReal.ofReal ((1 / 3) * Real.exp (u / 3))
          ≤ ENNReal.ofReal (2 * Real.exp (-u)) * ENNReal.ofReal ((1 / 3) * Real.exp (u / 3)) := by
            gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-u) * ((1 / 3) * Real.exp (u / 3))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 / 3) * Real.exp (-(2 / 3) * u)) := by
            congr 1
            have hexp : Real.exp (-u) * Real.exp (u / 3) = Real.exp (-(2 / 3) * u) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc
              2 * Real.exp (-u) * (1 / 3 * Real.exp (u / 3))
                  = (2 / 3) * (Real.exp (-u) * Real.exp (u / 3)) := by ring
              _ = (2 / 3) * Real.exp (-(2 / 3) * u) := by rw [hexp]
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ => -Real.exp (-(2 / 3) * u))
        ((2 / 3) * Real.exp (-(2 / 3) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -(2 / 3 : ℝ) * u) (-(2 / 3 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 / 3 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => -Real.exp (-(2 / 3 : ℝ) * u))
        (-(Real.exp (-(2 / 3 : ℝ) * x) * (-(2 / 3 : ℝ)))) x :=
      ((Real.hasDerivAt_exp (-(2 / 3 : ℝ) * x)).comp x h1).neg
    exact h2.congr_deriv (by ring)
  have htend : Filter.Tendsto (fun u : ℝ => -Real.exp (-(2 / 3) * u)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ => -(2 / 3 : ℝ) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-(2 / 3 : ℝ) * u))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.neg
  have hint : IntegrableOn (fun u : ℝ => (2 / 3) * Real.exp (-(2 / 3) * u)) (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (by fun_prop) hderiv (fun x _ => by positivity) htend
  have hval : ∫ u in Set.Ioi (0 : ℝ), (2 / 3) * Real.exp (-(2 / 3) * u) ∂volume = 1 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (by fun_prop) hderiv hint htend
    simpa using h
  have hint_eq : ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((2 / 3) * Real.exp (-(2 / 3) * u)) ∂volume = 1 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun u => by positivity), hval, ENNReal.ofReal_one]
  calc
    1 + ∫⁻ u in Set.Ioi (0 : ℝ),
        P {ω | u < Y ω ^ 2} * ENNReal.ofReal ((1 / 3) * Real.exp (u / 3)) ∂volume
        ≤ 1 + ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((2 / 3) * Real.exp (-(2 / 3) * u)) ∂volume := by gcongr
    _ = 1 + 1 := by rw [hint_eq]
    _ = 2 := by norm_num

private noncomputable def subgParam : NNReal := ⟨72 * Real.exp 1, by positivity⟩

private lemma hasSubgaussianMGF_of_unit_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : ∫ ω, Y ω ∂P = 0)
    (htail : ∀ x : ℝ, 0 ≤ x → P {ω | x < |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2))) :
    HasSubgaussianMGF Y subgParam P := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / 3)) ∂P ≤ 2 :=
    lintegral_exp_sq_div_three_le P Y hY htail
  have hint_exp : Integrable (fun ω => Real.exp (Y ω ^ 2 / 3)) P := by
    refine ⟨(by fun_prop : Measurable fun ω => Real.exp (Y ω ^ 2 / 3)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => le_of_lt (Real.exp_pos _))]
    exact lt_of_le_of_lt hlint (by norm_num)
  have hexp_le : ∫ ω, Real.exp (Y ω ^ 2 / 3) ∂P ≤ 2 := by
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all _ fun ω => le_of_lt (Real.exp_pos _))
    have h2 : ENNReal.ofReal (∫ ω, Real.exp (Y ω ^ 2 / 3) ∂P) ≤ ENNReal.ofReal 2 := by
      rw [h1]
      simpa using hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
  have hint_Y : Integrable Y P :=
    hint_exp.mono' hY.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_le_exp_sq_div_three (Y ω))
  have hint_mgf : ∀ s : ℝ, Integrable (fun ω => Real.exp (s * Y ω)) P := by
    intro s
    refine (hint_exp.const_mul (Real.exp (3 / 4 * s ^ 2))).mono'
      (by fun_prop : Measurable fun ω => Real.exp (s * Y ω)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_le_quad s (Y ω)
  refine ⟨hint_mgf, fun s => ?_⟩
  simp only [mgf]
  have htarget : (subgParam : ℝ) * s ^ 2 / 2 = 36 * Real.exp 1 * s ^ 2 := by
    change (72 * Real.exp 1) * s ^ 2 / 2 = 36 * Real.exp 1 * s ^ 2
    ring
  rw [htarget]
  by_cases hs : |s| ≤ 1
  · have hpt : ∀ ω, Real.exp (s * Y ω) ≤
        1 + s * Y ω + 3 * Real.exp 2 * s ^ 2 * Real.exp (Y ω ^ 2 / 3) := by
      intro ω
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (s * Y ω)
      have h2 := sq_mul_exp_abs_le s (Y ω) hs
      have h3 : (1 / 2) * (s * Y ω) ^ 2 * Real.exp |s * Y ω| =
          s ^ 2 * ((1 / 2) * Y ω ^ 2 * Real.exp |s * Y ω|) := by ring
      rw [h3] at h1
      have h4 : s ^ 2 * ((1 / 2) * Y ω ^ 2 * Real.exp |s * Y ω|) ≤
          s ^ 2 * (3 * Real.exp 2 * Real.exp (Y ω ^ 2 / 3)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
      linarith
    have h12 : Integrable (fun ω => 1 + s * Y ω) P :=
      (integrable_const (1 : ℝ)).add (hint_Y.const_mul s)
    have h3 : Integrable (fun ω => 3 * Real.exp 2 * s ^ 2 * Real.exp (Y ω ^ 2 / 3)) P :=
      hint_exp.const_mul (3 * Real.exp 2 * s ^ 2)
    have hint_rhs : Integrable
        (fun ω => 1 + s * Y ω + 3 * Real.exp 2 * s ^ 2 * Real.exp (Y ω ^ 2 / 3)) P :=
      h12.add h3
    have hle := integral_mono (hint_mgf s) hint_rhs hpt
    rw [integral_add h12 h3, integral_add (integrable_const (1 : ℝ)) (hint_Y.const_mul s),
        integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero,
        integral_const_mul] at hle
    have h6e2 : 1 + 3 * Real.exp 2 * s ^ 2 * ∫ ω, Real.exp (Y ω ^ 2 / 3) ∂P ≤
        1 + 6 * Real.exp 2 * s ^ 2 := by
      have hnn : 0 ≤ 3 * Real.exp 2 * s ^ 2 := by positivity
      nlinarith
    have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    have hcoef : 6 * Real.exp 2 * s ^ 2 ≤ 36 * Real.exp 1 * s ^ 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]
      have he0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      have h6 : 6 * (Real.exp 1 * Real.exp 1) ≤ 36 * Real.exp 1 := by nlinarith
      exact mul_le_mul_of_nonneg_right h6 (sq_nonneg s)
    calc
      ∫ ω, Real.exp (s * Y ω) ∂P ≤ 1 + 6 * Real.exp 2 * s ^ 2 := le_trans hle h6e2
      _ ≤ Real.exp (6 * Real.exp 2 * s ^ 2) := by linarith [Real.add_one_le_exp (6 * Real.exp 2 * s ^ 2)]
      _ ≤ Real.exp (36 * Real.exp 1 * s ^ 2) := Real.exp_le_exp.mpr hcoef
  · push Not at hs
    have hs2 : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
    have hle : ∫ ω, Real.exp (s * Y ω) ∂P ≤
        ∫ ω, Real.exp (3 / 4 * s ^ 2) * Real.exp (Y ω ^ 2 / 3) ∂P :=
      integral_mono (hint_mgf s) (hint_exp.const_mul _) (fun ω => exp_mul_le_quad s (Y ω))
    rw [integral_const_mul] at hle
    have h2le : (2 : ℝ) ≤ Real.exp (s ^ 2) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans h2e (Real.exp_le_exp.mpr hs2)
    have hcoef : s ^ 2 + 3 / 4 * s ^ 2 ≤ 36 * Real.exp 1 * s ^ 2 := by
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [sq_nonneg s]
    calc
      ∫ ω, Real.exp (s * Y ω) ∂P
          ≤ Real.exp (3 / 4 * s ^ 2) * 2 :=
            le_trans hle (mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _)))
      _ ≤ Real.exp (3 / 4 * s ^ 2) * Real.exp (s ^ 2) :=
            mul_le_mul_of_nonneg_left h2le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (s ^ 2 + 3 / 4 * s ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (36 * Real.exp 1 * s ^ 2) := Real.exp_le_exp.mpr hcoef

end SolNonstatNVLemma3

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (K : ℝ) (hK : 0 < K) (ε : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i)) (hind : iIndepFun ε P) (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (htail : ∀ i, IsTailSubGaussian (P.map (ε i)) K) :
    ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |(1 / (n : ℝ)) * ∑ i, ε i ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2))) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    calc
      P {ω | 0 < |(1 / (n : ℝ)) * ∑ i, ε i ω|} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal 2 := by norm_num
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let Y : Fin n → Ω → ℝ := fun i ω => ε i ω / K
  have hYmeas : ∀ i, Measurable (Y i) := fun i => (hmeas i).div_const K
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ x => x / K) (fun _ => measurable_id.div_const K)
  have hYmean : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    intro i
    simp [Y, integral_div, hmean i]
  have hYtail : ∀ i, ∀ x : ℝ, 0 ≤ x → P {ω | x < |Y i ω|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2)) := by
    intro i x hx
    have hset : {ω | x < |Y i ω|} = (ε i) ⁻¹' {y : ℝ | K * x < |y|} := by
      ext ω
      simp only [Y, Set.mem_ofPred_eq, Set.mem_preimage, abs_div, abs_of_pos hK, lt_div_iff₀ hK]
      rw [mul_comm]
    rw [hset]
    have hmap : P ((ε i) ⁻¹' {y : ℝ | K * x < |y|}) = (P.map (ε i)) {y : ℝ | K * x < |y|} := by
      rw [Measure.map_apply (hmeas i)]
      exact measurableSet_lt measurable_const continuous_abs.measurable
    rw [hmap]
    have h := htail i (K * x) (by positivity)
    have hsimp : -(K * x) ^ 2 / K ^ 2 = -x ^ 2 := by
      field_simp
    simpa [hsimp] using h
  have hsubg : ∀ i, HasSubgaussianMGF (Y i) SolNonstatNVLemma3.subgParam P :=
    fun i => SolNonstatNVLemma3.hasSubgaussianMGF_of_unit_tail P (Y i) (hYmeas i) (hYmean i) (hYtail i)
  have hsum : HasSubgaussianMGF (fun ω => ∑ i : Fin n, Y i ω)
      (∑ _i : Fin n, SolNonstatNVLemma3.subgParam) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hYind (fun i _ => hsubg i)
  have hsum_neg : HasSubgaussianMGF (fun ω => -∑ i : Fin n, Y i ω)
      (∑ _i : Fin n, SolNonstatNVLemma3.subgParam) P :=
    hsum.neg
  let u : ℝ := (n : ℝ) * t / K
  have hu : 0 ≤ u := by positivity
  have hsub : {ω | t < |(1 / (n : ℝ)) * ∑ i, ε i ω|} ⊆
      {ω | u ≤ ∑ i : Fin n, Y i ω} ∪ {ω | u ≤ -∑ i : Fin n, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_eq : ∑ i : Fin n, Y i ω = (∑ i : Fin n, ε i ω) / K := by
      simp [Y, Finset.sum_div]
    have h1 : t < |∑ i : Fin n, ε i ω| / (n : ℝ) := by
      simpa [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, div_eq_inv_mul] using hω
    have h2 : (n : ℝ) * t < |∑ i : Fin n, ε i ω| := by
      have := (lt_div_iff₀ hn_pos).mp h1
      linarith
    have h3 : u < |∑ i : Fin n, Y i ω| := by
      rw [hsum_eq, abs_div, abs_of_pos hK]
      exact (div_lt_div_iff_of_pos_right hK).mpr h2
    rcases le_or_gt 0 (∑ i : Fin n, Y i ω) with hnn | hneg
    · left
      rw [abs_of_nonneg hnn] at h3
      exact le_of_lt h3
    · right
      rw [abs_of_neg hneg] at h3
      exact le_of_lt h3
  have hpos_tail := hsum.measure_ge_le hu
  have hneg_tail := hsum_neg.measure_ge_le hu
  have hcoe_sum : ((∑ _i : Fin n, SolNonstatNVLemma3.subgParam : NNReal) : ℝ) =
      (n : ℝ) * (72 * Real.exp 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
    rfl
  have hexp_eq : -u ^ 2 / (2 * ((∑ _i : Fin n, SolNonstatNVLemma3.subgParam : NNReal) : ℝ)) =
      -((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2) := by
    rw [hcoe_sum]
    dsimp only [u]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK_ne : K ≠ 0 := ne_of_gt hK
    have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp
    ring
  rw [hexp_eq] at hpos_tail hneg_tail
  have hreal_le : P.real {ω | t < |(1 / (n : ℝ)) * ∑ i, ε i ω|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2)) := by
    calc
      P.real {ω | t < |(1 / (n : ℝ)) * ∑ i, ε i ω|}
          ≤ P.real ({ω | u ≤ ∑ i : Fin n, Y i ω} ∪ {ω | u ≤ -∑ i : Fin n, Y i ω}) :=
            measureReal_mono hsub
      _ ≤ P.real {ω | u ≤ ∑ i : Fin n, Y i ω} + P.real {ω | u ≤ -∑ i : Fin n, Y i ω} :=
            measureReal_union_le _ _
      _ ≤ Real.exp (-((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2)) +
            Real.exp (-((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2)) :=
            add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (-((n : ℝ) * t ^ 2) / (144 * Real.exp 1 * K ^ 2)) := by ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal_le
