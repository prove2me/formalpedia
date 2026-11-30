-- Prove2me | solution 1 for GaussProcSparsify.Optimal.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:05:22.558023+00:00
-- url     : https://prove2.me/submissions/d38b8fec-7585-4742-be16-6f29804b7cb6

import Mathlib
import Definitions.hex_87.hex_de.Def_GaussProcSparsify_Optimal_Gaussian
import Theorems.hex_10.hex_12.Thm_HighDimProb_RandomProcesses_gaussian_pi_integration_by_parts
import Theorems.hex_a9.hex_5c.Thm_HighDimProb_RandomProcesses_gaussian_integration_by_parts

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace F8

noncomputable def phi (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by unfold phi; positivity

lemma phi_continuous : Continuous phi := by unfold phi; fun_prop

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by unfold phi; ring_nf

lemma phi_anti {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : phi x ≤ phi y := by
  unfold phi
  gcongr

lemma gauss_eq : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (phi x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  congr 1
  funext x
  simp [gaussianPDF, gaussianPDFReal, phi]

lemma hasDerivAt_negphi (x : ℝ) : HasDerivAt (fun x => -phi x) (x * phi x) x := by
  unfold phi
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    exact (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  exact h2.neg.congr_deriv (by ring)

lemma tendsto_negphi : Tendsto (fun x => -phi x) atTop (nhds 0) := by
  unfold phi
  have h : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    have : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
    refine (tendsto_neg_atTop_atBot.comp this).congr (fun x => ?_)
    simp [neg_div]
  have h2 := (Real.tendsto_exp_atBot.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simpa using h2.neg

lemma tail_x_phi {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ x in Ioi y, ENNReal.ofReal (x * phi x) = ENNReal.ofReal (phi y) := by
  have hd : ∀ x ∈ Ici y, HasDerivAt (fun x => -phi x) (x * phi x) x :=
    fun x _ => hasDerivAt_negphi x
  have hpos : ∀ x ∈ Ioi y, 0 ≤ x * phi x := fun x hx =>
    mul_nonneg (le_trans hy (le_of_lt hx)) (phi_nonneg x)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos tendsto_negphi
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos tendsto_negphi
  rw [← ofReal_integral_eq_lintegral_ofReal hint, hval]
  · simp
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpos)

/-- weight -/
noncomputable def wt (x : ℝ) : ℝ := |x| + (Iic (1 : ℝ)).indicator 1 |x|

lemma wt_nonneg (x : ℝ) : 0 ≤ wt x := by
  unfold wt
  have : 0 ≤ (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) |x| := by
    unfold Set.indicator; split_ifs <;> norm_num
  positivity

lemma abs_le_wt (x : ℝ) : |x| ≤ wt x := by
  unfold wt
  have : 0 ≤ (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) |x| := by
    unfold Set.indicator; split_ifs <;> norm_num
  linarith

lemma one_le_wt (x : ℝ) : 1 ≤ wt x := by
  unfold wt Set.indicator
  split_ifs with h
  · simp
  · simp only [mem_Iic, not_le] at h; linarith

lemma wt_measurable : Measurable wt := by
  unfold wt
  exact (continuous_abs.measurable).add
    ((measurable_const.indicator measurableSet_Iic).comp continuous_abs.measurable)

lemma wt_neg (x : ℝ) : wt (-x) = wt x := by simp [wt]

lemma tail_bound {y : ℝ} (hy : 0 < y) :
    ∫⁻ x in Ici y, ENNReal.ofReal (wt x * phi x) ≤ 2 * ENNReal.ofReal (phi y) := by
  have hpt : ∀ x ∈ Ici y, ENNReal.ofReal (wt x * phi x) ≤
      ENNReal.ofReal (x * phi x) + (Icc y 1).indicator (fun _ => ENNReal.ofReal (phi y)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hy hx
    have habs : |x| = x := abs_of_pos hx0
    unfold wt
    rw [habs]
    by_cases h1 : x ≤ 1
    · have hmem : x ∈ Icc y 1 := ⟨hx, h1⟩
      rw [Set.indicator_of_mem (show x ∈ Iic (1:ℝ) from h1), Set.indicator_of_mem hmem]
      simp only [Pi.one_apply]
      rw [← ENNReal.ofReal_add (mul_nonneg hx0.le (phi_nonneg x)) (phi_nonneg y)]
      apply ENNReal.ofReal_le_ofReal
      have := phi_anti hy.le hx
      nlinarith
    · rw [Set.indicator_of_notMem (show x ∉ Iic (1:ℝ) from h1)]
      simp
  calc ∫⁻ x in Ici y, ENNReal.ofReal (wt x * phi x)
      ≤ ∫⁻ x in Ici y, (ENNReal.ofReal (x * phi x) +
          (Icc y 1).indicator (fun _ => ENNReal.ofReal (phi y)) x) :=
        setLIntegral_mono' measurableSet_Ici hpt
    _ = (∫⁻ x in Ici y, ENNReal.ofReal (x * phi x)) +
          ∫⁻ x in Ici y, (Icc y 1).indicator (fun _ => ENNReal.ofReal (phi y)) x := by
        rw [lintegral_add_left]
        exact (measurable_id.mul phi_continuous.measurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal (phi y) + ENNReal.ofReal (phi y) := by
        gcongr
        · rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, tail_x_phi hy.le]
        · rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
            setLIntegral_const]
          calc ENNReal.ofReal (phi y) * volume (Icc y 1 ∩ Ici y)
              ≤ ENNReal.ofReal (phi y) * 1 := by
                gcongr
                calc volume (Icc y 1 ∩ Ici y) ≤ volume (Icc y 1) := measure_mono inter_subset_left
                  _ = ENNReal.ofReal (1 - y) := Real.volume_Icc
                  _ ≤ 1 := by rw [ENNReal.ofReal_le_one]; linarith
            _ = _ := mul_one _
    _ = 2 * ENNReal.ofReal (phi y) := by rw [two_mul]

lemma ftc_bound (f : ℝ → ℝ) (hf : Differentiable ℝ f) {x : ℝ} (hx : 0 < x) :
    ‖f x - f 0‖ₑ ≤ ∫⁻ y in Ioc 0 x, ‖deriv f y‖ₑ := by
  by_cases htop : ∫⁻ y in Ioc 0 x, ‖deriv f y‖ₑ = ⊤
  · rw [htop]; exact le_top
  have hint : IntegrableOn (deriv f) (Ioc 0 x) :=
    ⟨(measurable_deriv f).aestronglyMeasurable, lt_top_iff_ne_top.2 htop⟩
  have hii : IntervalIntegrable (deriv f) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hf y).hasDerivAt) hii
  rw [← hftc, intervalIntegral.integral_of_le hx.le]
  exact enorm_integral_le_lintegral_enorm _

lemma half (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ ≤
      2 * ∫⁻ y in Ioi 0, ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ := by
  set S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (wt p.1 * phi p.1) * ‖deriv f p.2‖ₑ with hG
  have hGm : Measurable G :=
    ((wt_measurable.comp measurable_fst).mul (phi_continuous.measurable.comp measurable_fst)
      ).ennreal_ofReal.mul ((measurable_deriv f).comp measurable_snd).enorm
  have hH : Measurable (S.indicator G) := hGm.indicator hSm
  -- step 1
  have step1 : ∀ x ∈ Ioi (0:ℝ), ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ ≤
      ∫⁻ y, S.indicator G (x, y) := by
    intro x hx
    have heq : (fun y => S.indicator G (x, y)) =
        fun y => ENNReal.ofReal (wt x * phi x) * (Ioc 0 x).indicator (fun y => ‖deriv f y‖ₑ) y := by
      funext y
      by_cases hy : y ∈ Ioc 0 x
      · rw [Set.indicator_of_mem (show (x, y) ∈ S from hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show (x, y) ∉ S from hy), Set.indicator_of_notMem hy,
          mul_zero]
    rw [heq, lintegral_const_mul _ ((measurable_deriv f).enorm.indicator measurableSet_Ioc),
      lintegral_indicator measurableSet_Ioc]
    gcongr
    exact ftc_bound f hf hx
  -- step 2: inner integral after swap
  have step2 : ∀ y : ℝ, ∫⁻ x, S.indicator G (x, y) ≤
      (Ioi (0:ℝ)).indicator (fun y => 2 * (ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ)) y := by
    intro y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      have heq : (fun x => S.indicator G (x, y)) =
          fun x => ‖deriv f y‖ₑ * (Ici y).indicator (fun x => ENNReal.ofReal (wt x * phi x)) x := by
        funext x
        by_cases hx : y ≤ x
        · rw [Set.indicator_of_mem (show (x, y) ∈ S from ⟨hy, hx⟩),
            Set.indicator_of_mem (show x ∈ Ici y from hx), hG, mul_comm]
        · rw [Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hx h.2),
            Set.indicator_of_notMem (show x ∉ Ici y from hx), mul_zero]
      have hmeas : Measurable ((Ici y).indicator (fun x => ENNReal.ofReal (wt x * phi x))) :=
        (Measurable.ennreal_ofReal (wt_measurable.mul phi_continuous.measurable)).indicator
          measurableSet_Ici
      rw [heq, lintegral_const_mul _ hmeas, lintegral_indicator measurableSet_Ici]
      calc ‖deriv f y‖ₑ * ∫⁻ x in Ici y, ENNReal.ofReal (wt x * phi x)
          ≤ ‖deriv f y‖ₑ * (2 * ENNReal.ofReal (phi y)) := by gcongr; exact tail_bound hy
        _ = 2 * (ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ) := by ring
    · have hz : (fun x => S.indicator G (x, y)) = fun _ => 0 := by
        funext x
        exact Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.1) _
      rw [hz, lintegral_zero]
      exact zero_le
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ
      ≤ ∫⁻ x in Ioi 0, ∫⁻ y, S.indicator G (x, y) := setLIntegral_mono' measurableSet_Ioi step1
    _ ≤ ∫⁻ x, ∫⁻ y, S.indicator G (x, y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ x, S.indicator G (x, y) :=
        lintegral_lintegral_swap (hH.comp measurable_id).aemeasurable
    _ ≤ ∫⁻ y, (Ioi (0:ℝ)).indicator
          (fun y => 2 * (ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ)) y := lintegral_mono step2
    _ = 2 * ∫⁻ y in Ioi 0, ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul]
        exact phi_continuous.measurable.ennreal_ofReal.mul (measurable_deriv f).enorm

lemma neg_inv (g : ℝ → ℝ≥0∞) : ∫⁻ x, g (-x) = ∫⁻ x, g x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding g

lemma core_leb (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x, ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ ≤
      4 * ∫⁻ y, ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ := by
  set k : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ with hk
  have hkm : Measurable k :=
    (Measurable.ennreal_ofReal (wt_measurable.mul phi_continuous.measurable)).mul
      ((hf.continuous.sub continuous_const).measurable.enorm)
  have hpt : ∀ x, k x ≤ (Ioi (0:ℝ)).indicator k x +
      (Ioi (0:ℝ)).indicator (fun z => k (-z)) (-x) := by
    intro x
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Set.indicator_of_mem (show -x ∈ Ioi (0:ℝ) by simp [h]), neg_neg]
      exact le_add_self
    · simp [hk, h]
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
      exact le_self_add
  set fn : ℝ → ℝ := fun z => f (-z) with hfn
  have hfnd : Differentiable ℝ fn := hf.comp differentiable_neg
  have hkn : ∀ z, k (-z) = ENNReal.ofReal (wt z * phi z) * ‖fn z - fn 0‖ₑ := by
    intro z; simp [hk, hfn, wt_neg, phi_neg]
  have hdn : ∀ y, ‖deriv fn y‖ₑ = ‖deriv f (-y)‖ₑ := by
    intro y; rw [hfn, deriv_comp_neg]; simp
  set D : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (phi y) * ‖deriv f y‖ₑ with hD
  calc ∫⁻ x, k x
      ≤ ∫⁻ x, ((Ioi (0:ℝ)).indicator k x + (Ioi (0:ℝ)).indicator (fun z => k (-z)) (-x)) :=
        lintegral_mono hpt
    _ = (∫⁻ x, (Ioi (0:ℝ)).indicator k x) +
          ∫⁻ x, (Ioi (0:ℝ)).indicator (fun z => k (-z)) (-x) :=
        lintegral_add_left (hkm.indicator measurableSet_Ioi)
          (fun x => (Ioi (0:ℝ)).indicator (fun z => k (-z)) (-x))
    _ = (∫⁻ x in Ioi 0, k x) + ∫⁻ x in Ioi 0, k (-x) := by
        rw [neg_inv (fun x => (Ioi (0:ℝ)).indicator (fun z => k (-z)) x),
          lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi]
    _ ≤ 2 * (∫⁻ y in Ioi 0, D y) + 2 * ∫⁻ y in Ioi 0, ENNReal.ofReal (phi y) * ‖deriv fn y‖ₑ := by
        gcongr
        · exact half f hf
        · simp_rw [hkn]; exact half fn hfnd
    _ ≤ 2 * (∫⁻ y, D y) + 2 * ∫⁻ y, D (-y) := by
        refine add_le_add (mul_le_mul_right (setLIntegral_le_lintegral _ _) 2)
          (mul_le_mul_right (le_trans (setLIntegral_le_lintegral _ _) (le_of_eq ?_)) 2)
        exact lintegral_congr (fun y => by simp [hD, hdn, phi_neg])
    _ = 4 * ∫⁻ y, D y := by
        rw [neg_inv D]; ring

lemma core (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x, ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ ∂gaussianReal 0 1 ≤
      4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 := by
  have hpm : Measurable (fun x => ENNReal.ofReal (phi x)) := phi_continuous.measurable.ennreal_ofReal
  rw [gauss_eq, lintegral_withDensity_eq_lintegral_mul _ hpm
      (g := fun x => ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ)
      (wt_measurable.ennreal_ofReal.mul ((hf.continuous.sub continuous_const).measurable.enorm)),
    lintegral_withDensity_eq_lintegral_mul _ hpm (g := fun x => ‖deriv f x‖ₑ)
      (measurable_deriv f).enorm]
  have h1 : ((fun x => ENNReal.ofReal (phi x)) * fun x => ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ) =
      fun x => ENNReal.ofReal (wt x * phi x) * ‖f x - f 0‖ₑ := by
    funext x
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (wt_nonneg x)]; ring
  rw [h1]
  exact core_leb f hf

lemma c_lt_top : ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 < ⊤ :=
  (IsGaussian.integrable_id (μ := gaussianReal 0 1)).2

lemma enorm_le_wt (x : ℝ) : ‖x‖ₑ ≤ ENNReal.ofReal (wt x) := by
  rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (abs_le_wt x)

lemma one_le_ofReal_wt (x : ℝ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (wt x) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_wt x)

lemma enorm_sub_le' (a b : ℝ) : ‖a‖ₑ ≤ ‖b‖ₑ + ‖a - b‖ₑ := by
  calc ‖a‖ₑ = ‖b + (a - b)‖ₑ := by ring_nf
    _ ≤ ‖b‖ₑ + ‖a - b‖ₑ := enorm_add_le _ _

lemma le_wt_mul (x : ℝ) (e : ℝ≥0∞) : e ≤ ENNReal.ofReal (wt x) * e := by
  calc e = 1 * e := (one_mul e).symm
    _ ≤ _ := by gcongr; exact one_le_ofReal_wt x

lemma bound_f (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x, ‖f x‖ₑ ∂gaussianReal 0 1 ≤
      ‖f 0‖ₑ + 4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 := by
  calc ∫⁻ x, ‖f x‖ₑ ∂gaussianReal 0 1
      ≤ ∫⁻ x, (‖f 0‖ₑ + ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ) ∂gaussianReal 0 1 := by
        refine lintegral_mono (fun x => le_trans (enorm_sub_le' (f x) (f 0)) ?_)
        gcongr; exact le_wt_mul x _
    _ = ‖f 0‖ₑ + ∫⁻ x, ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ ∂gaussianReal 0 1 := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr; exact core f hf

lemma bound_f0 (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ‖f 0‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂gaussianReal 0 1 + 4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 := by
  calc ‖f 0‖ₑ = ∫⁻ _, ‖f 0‖ₑ ∂gaussianReal 0 1 := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, (‖f x‖ₑ + ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ) ∂gaussianReal 0 1 := by
        refine lintegral_mono (fun x => ?_)
        have h := enorm_sub_le' (f 0) (f x)
        rw [← enorm_neg (f 0 - f x), neg_sub] at h
        refine le_trans h ?_
        gcongr; exact le_wt_mul x _
    _ = ∫⁻ x, ‖f x‖ₑ ∂gaussianReal 0 1 +
          ∫⁻ x, ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ ∂gaussianReal 0 1 := by
        rw [lintegral_add_left hf.continuous.measurable.enorm]
    _ ≤ _ := by gcongr; exact core f hf

lemma bound_xf (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x, ‖x * f x‖ₑ ∂gaussianReal 0 1 ≤
      4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 + ‖f 0‖ₑ * ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 := by
  calc ∫⁻ x, ‖x * f x‖ₑ ∂gaussianReal 0 1
      ≤ ∫⁻ x, (ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ + ‖f 0‖ₑ * ‖x‖ₑ) ∂gaussianReal 0 1 := by
        refine lintegral_mono (fun x => ?_)
        rw [enorm_mul]
        calc ‖x‖ₑ * ‖f x‖ₑ ≤ ‖x‖ₑ * (‖f 0‖ₑ + ‖f x - f 0‖ₑ) := by
              gcongr; exact enorm_sub_le' _ _
          _ = ‖x‖ₑ * ‖f x - f 0‖ₑ + ‖f 0‖ₑ * ‖x‖ₑ := by ring
          _ ≤ _ := by gcongr; exact enorm_le_wt x
    _ = ∫⁻ x, ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ ∂gaussianReal 0 1 +
          ‖f 0‖ₑ * ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 := by
        have hm : Measurable (fun x => ENNReal.ofReal (wt x) * ‖f x - f 0‖ₑ) :=
          wt_measurable.ennreal_ofReal.mul ((hf.continuous.sub continuous_const).measurable.enorm)
        rw [lintegral_add_left hm, lintegral_const_mul _ (show Measurable (fun x : ℝ => ‖x‖ₑ) from measurable_id.enorm)]
    _ ≤ _ := by gcongr; exact core f hf

lemma slice_bound (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    ∫⁻ x, ‖x * f x‖ₑ ∂gaussianReal 0 1 ≤
      4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 +
        (∫⁻ x, ‖f x‖ₑ ∂gaussianReal 0 1 + 4 * ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1) *
          ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 :=
  le_trans (bound_xf f hf) (by gcongr; exact bound_f0 f hf)

lemma one_d (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hd : Integrable (deriv f) (gaussianReal 0 1)) :
    (∫ g, g * f g ∂gaussianReal 0 1) = ∫ g, deriv f g ∂gaussianReal 0 1 := by
  have hdf : ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal 0 1 < ⊤ := hd.2
  have hfi : Integrable f (gaussianReal 0 1) := by
    refine ⟨hf.continuous.aestronglyMeasurable, lt_of_le_of_lt (bound_f f hf) ?_⟩
    exact ENNReal.add_lt_top.2 ⟨enorm_lt_top, ENNReal.mul_lt_top (by norm_num) hdf⟩
  have hxf : Integrable (fun x => x * f x) (gaussianReal 0 1) := by
    refine ⟨(continuous_id.mul hf.continuous).aestronglyMeasurable,
      lt_of_le_of_lt (bound_xf f hf) ?_⟩
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hdf,
      ENNReal.mul_lt_top enorm_lt_top c_lt_top⟩
  exact (HighDimProb.RandomProcesses.gaussian_integration_by_parts
    (fun x => (hf x).hasDerivAt) hfi hd hxf).symm

lemma slice_eq {m : ℕ} (j : Fin (m + 1)) (h : (Fin (m + 1) → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h x ∂Measure.pi (fun _ : Fin (m + 1) => gaussianReal 0 1) =
      ∫⁻ y, ∫⁻ t, h (Fin.insertNth j t y) ∂gaussianReal 0 1
        ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) j
  rw [← hmp.symm.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurableEmbedding h]
  rw [lintegral_prod_symm' (fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
    (hh.comp (MeasurableEquiv.measurable _))]
  rfl

lemma slice_meas {m : ℕ} (j : Fin (m + 1)) (h : (Fin (m + 1) → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    Measurable (fun y : Fin m → ℝ => ∫⁻ t, h (Fin.insertNth j t y) ∂gaussianReal 0 1) := by
  have : Measurable (fun p : ℝ × (Fin m → ℝ) => h (Fin.insertNth j p.1 p.2)) :=
    hh.comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurable
  exact this.lintegral_prod_left'

open GaussProcSparsify.Optimal in
lemma nd (m : ℕ) (F : Vec (m + 1) → ℝ) (hF : ContDiff ℝ 1 F) (hFi : Integrable F (gaussian (m + 1)))
    (hdi : ∀ i : Fin (m + 1), Integrable
      (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) (gaussian (m + 1)))
    (j : Fin (m + 1)) :
    (∫ g, g j * F g ∂gaussian (m + 1)) =
      ∫ g, fderiv ℝ F g (EuclideanSpace.single j 1) ∂gaussian (m + 1) := by
  set P := Measure.pi (fun _ : Fin (m + 1) => gaussianReal 0 1) with hP
  have hmap : P.map (WithLp.toLp 2) = gaussian (m + 1) := by
    unfold gaussian; exact map_pi_eq_stdGaussian
  have htoLp : Measurable (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Vec (m + 1)) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurable
  have hcLp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Vec (m + 1)) :=
    PiLp.continuous_toLp 2 _
  set f : (Fin (m + 1) → ℝ) → ℝ := fun x => F (WithLp.toLp 2 x) with hfdef
  set df : (Fin (m + 1) → ℝ) → ℝ :=
    fun x => fderiv ℝ F (WithLp.toLp 2 x) (EuclideanSpace.single j 1) with hdfdef
  have hFd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z :=
    fun z => ((hF.differentiable (by norm_num)) z).hasFDerivAt
  have hFc : Continuous F := hF.continuous
  have hfc : Continuous f := hFc.comp hcLp
  have hdfc : Continuous df :=
    ((hF.continuous_fderiv (by norm_num)).comp hcLp).clm_apply continuous_const
  have hline : ∀ (x : Fin (m + 1) → ℝ) (t : ℝ),
      HasDerivAt (fun y => (WithLp.toLp 2 (Function.update x j y) : Vec (m + 1)))
        (EuclideanSpace.single j 1 : Vec (m + 1)) t := by
    intro x t
    have heq : (fun y => (WithLp.toLp 2 (Function.update x j y) : Vec (m + 1))) =
        fun y => WithLp.toLp 2 (Function.update x j 0) + y • EuclideanSpace.single j (1 : ℝ) := by
      funext y
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [heq]
    exact (((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add _).congr_deriv
      (by simp)
  have hderiv : ∀ (x : Fin (m + 1) → ℝ) (t : ℝ),
      HasDerivAt (fun y => f (Function.update x j y)) (df (Function.update x j t)) t :=
    fun x t => (hFd _).comp_hasDerivAt t (hline x t)
  have hfP : Integrable f P := by
    have h := hFi; rw [← hmap] at h
    exact (integrable_map_measure h.1 htoLp.aemeasurable).1 h
  have hdfP : Integrable df P := by
    have h := hdi j; rw [← hmap] at h
    exact (integrable_map_measure h.1 htoLp.aemeasurable).1 h
  -- slices
  have hslice : ∀ (y : Fin m → ℝ) (t : ℝ),
      HasDerivAt (fun t => f (Fin.insertNth j t y)) (df (Fin.insertNth j t y)) t := by
    intro y t
    have h := hderiv (Fin.insertNth j 0 y) t
    simp only [Fin.update_insertNth] at h
    exact h
  have hsd : ∀ y : Fin m → ℝ, Differentiable ℝ (fun t => f (Fin.insertNth j t y)) :=
    fun y t => (hslice y t).differentiableAt
  have hsdd : ∀ y : Fin m → ℝ, deriv (fun t => f (Fin.insertNth j t y)) =
      fun t => df (Fin.insertNth j t y) := fun y => funext fun t => (hslice y t).deriv
  set c := ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 with hc
  set A : (Fin m → ℝ) → ℝ≥0∞ := fun y => ∫⁻ t, ‖df (Fin.insertNth j t y)‖ₑ ∂gaussianReal 0 1
    with hA
  set B : (Fin m → ℝ) → ℝ≥0∞ := fun y => ∫⁻ t, ‖f (Fin.insertNth j t y)‖ₑ ∂gaussianReal 0 1
    with hB
  have hAm : Measurable A := slice_meas j _ hdfc.measurable.enorm
  have hBm : Measurable B := slice_meas j _ hfc.measurable.enorm
  have hAint : ∫⁻ y, A y ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) = ∫⁻ x, ‖df x‖ₑ ∂P :=
    (slice_eq j _ hdfc.measurable.enorm).symm
  have hBint : ∫⁻ y, B y ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) = ∫⁻ x, ‖f x‖ₑ ∂P :=
    (slice_eq j _ hfc.measurable.enorm).symm
  have hxfc : Continuous (fun x : Fin (m + 1) → ℝ => x j * f x) :=
    (continuous_apply j).mul hfc
  have hxf : Integrable (fun x => x j * f x) P := by
    refine ⟨hxfc.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖x j * f x‖ₑ ∂P < ⊤
    rw [slice_eq j _ hxfc.measurable.enorm]
    have hpt : ∀ y : Fin m → ℝ,
        ∫⁻ t, ‖(Fin.insertNth j t y : Fin (m + 1) → ℝ) j * f (Fin.insertNth j t y)‖ₑ
          ∂gaussianReal 0 1 ≤ 4 * A y + (B y + 4 * A y) * c := by
      intro y
      have h := slice_bound (fun t => f (Fin.insertNth j t y)) (hsd y)
      rw [hsdd y] at h
      simp only [Fin.insertNth_apply_same]
      exact h
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have e1 : ∫⁻ y, (4 * A y + (B y + 4 * A y) * c) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1)
        = 4 * ∫⁻ x, ‖df x‖ₑ ∂P + ((∫⁻ x, ‖f x‖ₑ ∂P) + 4 * ∫⁻ x, ‖df x‖ₑ ∂P) * c := by
      rw [lintegral_add_left (hAm.const_mul 4), lintegral_mul_const c
        (show Measurable (fun a => B a + 4 * A a) from hBm.add (hAm.const_mul 4)),
        lintegral_add_left hBm, lintegral_const_mul _ hAm, hAint, hBint]
    rw [e1]
    have h1 : ∫⁻ x, ‖df x‖ₑ ∂P < ⊤ := hdfP.2
    have h2 : ∫⁻ x, ‖f x‖ₑ ∂P < ⊤ := hfP.2
    have h3 : c < ⊤ := c_lt_top
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) h1,
      ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨h2, ENNReal.mul_lt_top (by norm_num) h1⟩) h3⟩
  have hibp := HighDimProb.RandomProcesses.gaussian_pi_integration_by_parts j hderiv hfP hdfP hxf
  rw [← hmap, integral_map (f := fun g : Vec (m + 1) => g j * F g) htoLp.aemeasurable
      ((PiLp.continuous_apply 2 _ j).mul hFc).aestronglyMeasurable,
    integral_map (f := fun g : Vec (m + 1) => fderiv ℝ F g (EuclideanSpace.single j 1))
      htoLp.aemeasurable
      ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable]
  rw [← hibp]

end F8

open GaussProcSparsify.Optimal

theorem solution :
    (∀ f : ℝ → ℝ, Differentiable ℝ f → Integrable (deriv f) (gaussianReal 0 1) →
      (∫ g, g * f g ∂gaussianReal 0 1) = ∫ g, deriv f g ∂gaussianReal 0 1) ∧
    (∀ (n : ℕ) (F : Vec n → ℝ), ContDiff ℝ 1 F → Integrable F (gaussian n) →
      (∀ i : Fin n, Integrable
        (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) (gaussian n)) →
      ∀ j : Fin n,
        (∫ g, g j * F g ∂gaussian n) =
          ∫ g, fderiv ℝ F g (EuclideanSpace.single j 1) ∂gaussian n) := by
  refine ⟨fun f hf hd => F8.one_d f hf hd, ?_⟩
  intro n F hF hFi hdi j
  cases n with
  | zero => exact j.elim0
  | succ m => exact F8.nd m F hF hFi hdi j
