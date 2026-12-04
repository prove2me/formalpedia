-- Prove2me | solution 1 for RoughSurfaceScattering.lemma32_l2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T11:54:51.667265+00:00
-- url     : https://prove2.me/submissions/06a5b698-4e36-400a-b3e3-6b479fe1fc9d

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

-- ===== part A =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

/-- the kernel `(1+|u|)^{-3/2}` -/
def ph (u : ℝ) : ℝ := (1 + |u|) ^ (-(3 / 2 : ℝ))

lemma ph_pos (u : ℝ) : 0 < ph u := Real.rpow_pos_of_pos (by positivity) _

lemma ph_le_one (u : ℝ) : ph u ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by norm_num)

lemma ph_cont : Continuous ph := by
  unfold ph
  exact (continuous_const.add continuous_abs).rpow_const fun u =>
    Or.inl (by simp only [Pi.add_apply]; have := abs_nonneg u; linarith)

lemma ph_meas : Measurable ph := ph_cont.measurable

lemma hasDeriv_prim (u : ℝ) (hu : -1 < u) :
    HasDerivAt (fun x : ℝ => -2 * (1 + x) ^ (-(1 / 2 : ℝ))) ((1 + u) ^ (-(3 / 2 : ℝ))) u := by
  have h1 : 0 < 1 + u := by linarith
  have := ((hasDerivAt_id u).const_add 1).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1.ne')
  have h2 := this.const_mul (-2)
  simp only [id] at h2
  refine h2.congr_deriv ?_
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num]; ring

lemma tendsto_prim : Tendsto (fun x : ℝ => -2 * (1 + x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have : Tendsto (fun x : ℝ => (1 + x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  simpa using this.const_mul (-2)

lemma tail_int (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => (1 + u) ^ (-(3 / 2 : ℝ))) (Ioi c) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun x : ℝ => -2 * (1 + x) ^ (-(1 / 2 : ℝ)))
    ?_ (fun u hu => hasDeriv_prim u (by linarith [mem_Ioi.mp hu]))
    (fun u hu => Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) _) tendsto_prim
  exact ((hasDeriv_prim c (by linarith)).continuousAt).continuousWithinAt

/-- `∫_{u > c} (1+u)^{-3/2} = 2 (1+c)^{-1/2}` for `c ≥ 0` -/
lemma tail_eq (c : ℝ) (hc : 0 ≤ c) :
    ∫ u in Ioi c, (1 + u) ^ (-(3 / 2 : ℝ)) = 2 * (1 + c) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun x : ℝ => -2 * (1 + x) ^ (-(1 / 2 : ℝ)))
    ((hasDeriv_prim c (by linarith)).continuousAt.continuousWithinAt)
    (fun u hu => hasDeriv_prim u (by linarith [mem_Ioi.mp hu])) (tail_int c hc) tendsto_prim]
  ring


lemma ph_eq_of_nonneg (u : ℝ) (hu : 0 ≤ u) : ph u = (1 + u) ^ (-(3 / 2 : ℝ)) := by
  rw [ph, abs_of_nonneg hu]

lemma ph_neg (u : ℝ) : ph (-u) = ph u := by rw [ph, ph, abs_neg]

lemma lint_Ioi (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ u in Ioi c, ENNReal.ofReal (ph u) = ENNReal.ofReal (2 * (1 + c) ^ (-(1 / 2 : ℝ))) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] fun u : ℝ => (1 + u) ^ (-(3 / 2 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu =>
      Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) _)
  rw [← tail_eq c hc, ofReal_integral_eq_lintegral_ofReal (tail_int c hc) hnn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [ph_eq_of_nonneg u (le_trans hc (le_of_lt hu))]

lemma lint_Iio (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ u in Iio (-c), ENNReal.ofReal (ph u) = ENNReal.ofReal (2 * (1 + c) ^ (-(1 / 2 : ℝ))) := by
  rw [← lint_Ioi c hc]
  have h := lintegral_neg_eq_self (μ := volume) (fun u => (Iio (-c)).indicator (fun u => ENNReal.ofReal (ph u)) u)
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi, ← h]
  congr 1; funext u
  simp only [indicator, mem_Iio, mem_Ioi, neg_lt_neg_iff, ph_neg]

lemma lint_total : ∫⁻ u, ENNReal.ofReal (ph u) ≤ ENNReal.ofReal 4 := by
  set g : ℝ → ENNReal := fun u => ENNReal.ofReal (ph u)
  have h1 := lint_Iio 0 le_rfl
  have h2 := lint_Ioi 0 le_rfl
  have hs : (univ : Set ℝ) ⊆ Iio (-0) ∪ Ici 0 := fun u _ => by
    rcases lt_or_ge u 0 with h | h
    · left; simpa using h
    · right; exact h
  have hu := lintegral_union_le (μ := volume) g (Iio (-0)) (Ici 0)
  have hm := lintegral_mono_set (μ := volume) (f := g) hs
  rw [Measure.restrict_univ] at hm
  have he : ∫⁻ u in Ici (0:ℝ), g u = ∫⁻ u in Ioi (0:ℝ), g u := setLIntegral_congr Ioi_ae_eq_Ici.symm
  have h4 : ENNReal.ofReal (2 * (1 + 0) ^ (-(1 / 2 : ℝ))) + ENNReal.ofReal (2 * (1 + 0) ^ (-(1 / 2 : ℝ)))
      = ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  calc ∫⁻ u, g u ≤ _ := hm
    _ ≤ _ := hu
    _ = _ := by rw [he, h1, h2, h4]

lemma lint_Ioi_shift (s c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (s + c), ENNReal.ofReal (ph (s - t)) = ENNReal.ofReal (2 * (1 + c) ^ (-(1 / 2 : ℝ))) := by
  rw [← lint_Ioi c hc, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self (μ := volume) _ s]
  congr 1; funext t
  simp only [indicator, mem_Ioi]
  rw [show s - (t + s) = -t by ring, ph_neg]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)

lemma lint_Iio_shift (s c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in Iio (s - c), ENNReal.ofReal (ph (s - t)) = ENNReal.ofReal (2 * (1 + c) ^ (-(1 / 2 : ℝ))) := by
  rw [← lint_Iio c hc, ← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Iio,
    ← lintegral_add_right_eq_self (μ := volume) _ s]
  congr 1; funext t
  simp only [indicator, mem_Iio]
  rw [show s - (t + s) = -t by ring, ph_neg]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)

lemma lint_compl (A s : ℝ) (hs : |s| ≤ A) :
    ∫⁻ t in (Icc (-A) A)ᶜ, ENNReal.ofReal (ph (s - t)) ≤
      ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 2 : ℝ))) := by
  set c := A - |s| with hc_def
  have hc : 0 ≤ c := by linarith
  have hsub : (Icc (-A) A)ᶜ ⊆ Iio (s - c) ∪ Ioi (s + c) := by
    intro t ht
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    have h1 := neg_abs_le s; have h2 := le_abs_self s
    rcases ht with h | h
    · left; show t < s - c; linarith
    · right; show s + c < t; linarith
  calc _ ≤ ∫⁻ t in Iio (s - c) ∪ Ioi (s + c), ENNReal.ofReal (ph (s - t)) := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by
      rw [lint_Iio_shift s c hc, lint_Ioi_shift s c hc, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      ring_nf

lemma lint_all (s : ℝ) : ∫⁻ t, ENNReal.ofReal (ph (s - t)) ≤ ENNReal.ofReal 4 := by
  have h := lintegral_sub_left_eq_self (μ := volume) (fun u => ENNReal.ofReal (ph u)) s
  rw [h]; exact lint_total

end L32

end

-- ===== part B =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

lemma cs_ennreal {μ : Measure ℝ} (a b : ℝ → ENNReal) (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * (∫⁻ x, b x ^ 2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simp only [Pi.mul_apply] at h
  have e : ∀ c : ENNReal, c ^ (2 : ℝ) = c ^ 2 := fun c => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [e] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

variable (f : ℝ → ℝ)

/-- `∫_T φ(s-t) f(t) dt` as a lintegral -/
def LG (T : Set ℝ) (s : ℝ) : ENNReal := ∫⁻ t in T, ENNReal.ofReal (ph (s - t) * f t)
/-- `∫_T φ(s-t) f(t)² dt` -/
def LQ (T : Set ℝ) (s : ℝ) : ENNReal := ∫⁻ t in T, ENNReal.ofReal (ph (s - t) * f t ^ 2)
/-- `∫_T φ(s-t) dt` -/
def LP (T : Set ℝ) (s : ℝ) : ENNReal := ∫⁻ t in T, ENNReal.ofReal (ph (s - t))

variable {f}

lemma LG_sq (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (T : Set ℝ) (s : ℝ) :
    LG f T s ^ 2 ≤ LP T s * LQ f T s := by
  have hm1 : Measurable fun t => ENNReal.ofReal (Real.sqrt (ph (s - t))) :=
    ((ph_meas.comp (measurable_const.sub measurable_id)).sqrt).ennreal_ofReal
  have hm2 : Measurable fun t => ENNReal.ofReal (Real.sqrt (ph (s - t)) * f t) :=
    (((ph_meas.comp (measurable_const.sub measurable_id)).sqrt).mul hfm).ennreal_ofReal
  have h := cs_ennreal (μ := volume.restrict T) _ _ hm1.aemeasurable hm2.aemeasurable
  have e1 : ∀ t, ENNReal.ofReal (Real.sqrt (ph (s - t))) * ENNReal.ofReal (Real.sqrt (ph (s - t)) * f t)
      = ENNReal.ofReal (ph (s - t) * f t) := fun t => by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
      Real.mul_self_sqrt (ph_pos _).le]
  have e2 : ∀ t, ENNReal.ofReal (Real.sqrt (ph (s - t))) ^ 2 = ENNReal.ofReal (ph (s - t)) := fun t => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (ph_pos _).le]
  have e3 : ∀ t, ENNReal.ofReal (Real.sqrt (ph (s - t)) * f t) ^ 2 = ENNReal.ofReal (ph (s - t) * f t ^ 2) :=
    fun t => by
    rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hf0 t)), mul_pow,
      Real.sq_sqrt (ph_pos _).le]
  simp only [e1, e2, e3] at h
  exact h

lemma LP_le (T : Set ℝ) (s : ℝ) : LP T s ≤ ENNReal.ofReal 4 :=
  le_trans (setLIntegral_le_lintegral _ _) (lint_all s)

lemma LG_le_M (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (T : Set ℝ) (s : ℝ) :
    LG f T s ≤ ENNReal.ofReal M * LP T s := by
  rw [LP, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul (le_trans (hf0 t) (hM t))]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM t) (ph_pos _).le)

end L32

end

-- ===== part C =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

lemma meas_ker (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (Function.uncurry fun s t : ℝ => ENNReal.ofReal (ph (s - t) * g t)) :=
  ((ph_meas.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).ennreal_ofReal

/-- Tonelli: `∫_S LQ_T(s) ds = ∫_T q(t) ∫_S φ(s-t) ds dt`, generalized to any weight `g`. -/
lemma swap_ker (hfm : Measurable f) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (S T : Set ℝ) :
    ∫⁻ s in S, ∫⁻ t in T, ENNReal.ofReal (ph (s - t) * g t) =
      ∫⁻ t in T, ENNReal.ofReal (g t) * ∫⁻ s in S, ENNReal.ofReal (ph (t - s)) := by
  rw [lintegral_lintegral_swap (meas_ker g hg).aemeasurable]
  congr 1; funext t
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext s
  rw [← ENNReal.ofReal_mul (hg0 t), mul_comm, show ph (s - t) = ph (t - s) by rw [← ph_neg, neg_sub]]

/-- the `T₁` bound for fixed `A`. -/
lemma U1_bound (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (A : ℝ) :
    ∫⁻ s in (Icc (-A) A)ᶜ, LG f (Icc (-A) A) s ^ 2 ≤
      ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2) *
        ENNReal.ofReal (4 * (4 * (1 + (A - |t|)) ^ (-(1 / 2 : ℝ)))) := by
  calc _ ≤ ∫⁻ s in (Icc (-A) A)ᶜ, ENNReal.ofReal 4 * LQ f (Icc (-A) A) s :=
        lintegral_mono fun s => le_trans (LG_sq hfm hf0 _ s) (by gcongr; exact LP_le _ s)
    _ = ENNReal.ofReal 4 * ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2) *
          ∫⁻ s in (Icc (-A) A)ᶜ, ENNReal.ofReal (ph (t - s)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact swap_ker hfm (fun t => f t ^ 2) (hfm.pow_const 2) (fun t => sq_nonneg _) _ _
    _ ≤ ENNReal.ofReal 4 * ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2) *
          ENNReal.ofReal (4 * (1 + (A - |t|)) ^ (-(1 / 2 : ℝ))) := by
        gcongr 1
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        gcongr
        exact lint_compl A t (abs_le.mpr ht)
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext t
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num)]


lemma LQ_meas (hfm : Measurable f) (T : Set ℝ) : Measurable (LQ f T) := by
  have := (meas_ker (fun t => f t ^ 2) (hfm.pow_const 2)).lintegral_prod_right' (ν := volume.restrict T)
  exact this

lemma LG_mono_set (T T' : Set ℝ) (h : T ⊆ T') (s : ℝ) : LG f T s ≤ LG f T' s :=
  lintegral_mono_set h
lemma LQ_mono_set (T T' : Set ℝ) (h : T ⊆ T') (s : ℝ) : LQ f T s ≤ LQ f T' s :=
  lintegral_mono_set h
lemma LP_mono_set (T T' : Set ℝ) (h : T ⊆ T') (s : ℝ) : LP T s ≤ LP T' s :=
  lintegral_mono_set h

lemma rpow_quarter_sq (x : ℝ) (hx : 0 ≤ x) :
    ((x) ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- pointwise bound for the integrand of `T₂` -/
lemma U2_point (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (A B s : ℝ) (hAB : A ≤ 2 * B) (hs : |s| ≤ A) :
    LG f (Icc (-A) A)ᶜ s * LG f (Icc (-A) A) s ≤
      ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) * LQ f (Icc (-(4 * B)) (4 * B)) s +
      ENNReal.ofReal (4 * M * (1 + 2 * B) ^ (-(1 / 2 : ℝ))) * LG f (Icc (-A) A) s := by
  set T := Icc (-A) A
  set T4 := Icc (-(4 * B)) (4 * B)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg s) hs
  have hTT4 : T ⊆ T4 := Icc_subset_Icc (by linarith) (by linarith)
  have hsplit : LG f Tᶜ s ≤ LG f (Tᶜ ∩ T4) s + LG f T4ᶜ s := by
    have hsub : Tᶜ ⊆ (Tᶜ ∩ T4) ∪ T4ᶜ := fun t ht => by
      by_cases h : t ∈ T4
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    exact le_trans (lintegral_mono_set hsub) (lintegral_union_le _ _ _)
  -- far part
  have hfar : LG f T4ᶜ s ≤ ENNReal.ofReal (4 * M * (1 + 2 * B) ^ (-(1 / 2 : ℝ))) := by
    have hM0 : 0 ≤ M := le_trans (hf0 0) (hM 0)
    refine le_trans (LG_le_M hf0 M hM _ s) ?_
    have hs4 : |s| ≤ 4 * B := by linarith
    have hc := lint_compl (4 * B) s hs4
    refine le_trans (mul_le_mul' le_rfl hc) ?_
    rw [← ENNReal.ofReal_mul hM0]
    apply ENNReal.ofReal_le_ofReal
    have : (1 + (4 * B - |s|)) ^ (-(1 / 2 : ℝ)) ≤ (1 + 2 * B) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    nlinarith
  -- near part
  have hnear : LG f (Tᶜ ∩ T4) s * LG f T s ≤
      ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) * LQ f T4 s := by
    have h1 : LG f (Tᶜ ∩ T4) s ^ 2 ≤ ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 2 : ℝ))) * LQ f T4 s :=
      le_trans (LG_sq hfm hf0 _ s) (by
        gcongr
        · exact le_trans (LP_mono_set _ _ inter_subset_left s) (lint_compl A s hs)
        · exact LQ_mono_set _ _ inter_subset_right s)
    have h2 : LG f T s ^ 2 ≤ ENNReal.ofReal 4 * LQ f T4 s :=
      le_trans (LG_sq hfm hf0 _ s) (by gcongr; exact LP_le _ s; exact LQ_mono_set _ _ hTT4 s)
    have hw : 0 ≤ (1 + (A - |s|)) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    calc (LG f (Tᶜ ∩ T4) s * LG f T s) ^ 2 = LG f (Tᶜ ∩ T4) s ^ 2 * LG f T s ^ 2 := mul_pow _ _ _
      _ ≤ (ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 2 : ℝ))) * LQ f T4 s) *
          (ENNReal.ofReal 4 * LQ f T4 s) := mul_le_mul' h1 h2
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          mul_pow, mul_pow, ← ENNReal.ofReal_pow hw, rpow_quarter_sq _ (by linarith)]
        ring
  calc LG f Tᶜ s * LG f T s ≤ (LG f (Tᶜ ∩ T4) s + LG f T4ᶜ s) * LG f T s := by gcongr
    _ = LG f (Tᶜ ∩ T4) s * LG f T s + LG f T4ᶜ s * LG f T s := add_mul _ _ _
    _ ≤ _ := add_le_add hnear (by gcongr)

lemma amgm_real (M c f l : ℝ) (hl : 0 < l) :
    4 * (4 * M * c) * f ≤ 8 * l * M ^ 2 * c ^ 2 + 8 / l * f ^ 2 := by
  have h : 0 ≤ 8 / l * (l * M * c - f) ^ 2 := by positivity
  have e : 8 / l * (l * M * c - f) ^ 2 = 8 * l * M ^ 2 * c ^ 2 + 8 / l * f ^ 2 - 16 * M * c * f := by
    field_simp; ring
  linarith

lemma U2_bound (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (A B l : ℝ) (hl : 0 < l) (hA0 : 0 ≤ A) (hAB : A ≤ 2 * B) :
    ∫⁻ s in Icc (-A) A, LG f (Icc (-A) A)ᶜ s * LG f (Icc (-A) A) s ≤
      (∫⁻ s in Icc (-A) A, ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) *
          LQ f (Icc (-(4 * B)) (4 * B)) s) +
        (ENNReal.ofReal (16 * l * M ^ 2) +
          ENNReal.ofReal (8 / l) * ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2)) := by
  set T := Icc (-A) A
  set c0 := (1 + 2 * B) ^ (-(1 / 2 : ℝ))
  have hB : 0 ≤ B := by linarith
  have hc0 : 0 ≤ c0 := Real.rpow_nonneg (by linarith) _
  have hc0sq : c0 ^ 2 = (1 + 2 * B)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [Real.rpow_neg_one]
  have hmeasW : Measurable fun s : ℝ => ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) := by
    apply Measurable.ennreal_ofReal
    exact (measurable_const.mul ((measurable_const.add (measurable_const.sub measurable_id.abs)).pow_const _))
  calc _ ≤ ∫⁻ s in T, (ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) *
          LQ f (Icc (-(4 * B)) (4 * B)) s +
          ENNReal.ofReal (4 * M * c0) * LG f T s) :=
        setLIntegral_mono' measurableSet_Icc fun s hs => U2_point hfm hf0 M hM A B s hAB (abs_le.mpr hs)
    _ = (∫⁻ s in T, ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) *
          LQ f (Icc (-(4 * B)) (4 * B)) s) +
          ∫⁻ s in T, ENNReal.ofReal (4 * M * c0) * LG f T s :=
        by
          have hmm : Measurable fun s => ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) *
              LQ f (Icc (-(4 * B)) (4 * B)) s := hmeasW.mul (LQ_meas hfm _)
          exact lintegral_add_left hmm _
    _ ≤ _ := by
      gcongr
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsw : ∫⁻ s in T, LG f T s = ∫⁻ t in T, ENNReal.ofReal (f t) * LP T t := by
        have := swap_ker hfm f hfm hf0 T T
        simpa [LG, LP] using this
      rw [hsw]
      calc ENNReal.ofReal (4 * M * c0) * ∫⁻ t in T, ENNReal.ofReal (f t) * LP T t
          ≤ ENNReal.ofReal (4 * M * c0) * ∫⁻ t in T, ENNReal.ofReal (f t) * ENNReal.ofReal 4 := by
            gcongr with t; exact LP_le T t
        _ = ∫⁻ t in T, ENNReal.ofReal (4 * (4 * M * c0) * f t) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext t
            have hM0 : 0 ≤ M := le_trans (hf0 0) (hM 0)
            rw [← ENNReal.ofReal_mul (hf0 t), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ∫⁻ t in T, (ENNReal.ofReal (8 * l * M ^ 2 * c0 ^ 2) +
              ENNReal.ofReal (8 / l) * ENNReal.ofReal (f t ^ 2)) := by
            refine lintegral_mono fun t => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (amgm_real M c0 (f t) l hl)
        _ = ENNReal.ofReal (8 * l * M ^ 2 * c0 ^ 2) * volume T +
              ENNReal.ofReal (8 / l) * ∫⁻ t in T, ENNReal.ofReal (f t ^ 2) := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            gcongr
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [hc0sq]
            have h1 : 0 < 1 + 2 * B := by linarith
            have h2 : (A - -A) ≤ 2 * (1 + 2 * B) := by linarith
            calc 8 * l * M ^ 2 * (1 + 2 * B)⁻¹ * (A - -A)
                = 8 * l * M ^ 2 * ((A - -A) / (1 + 2 * B)) := by ring
              _ ≤ 8 * l * M ^ 2 * 2 := by
                  gcongr; exact (div_le_iff₀ h1).mpr h2
              _ = 16 * l * M ^ 2 := by ring

end L32

end

-- ===== part D =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

lemma wint (r L : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) :
    ∫⁻ v in Icc 0 L, ENNReal.ofReal ((1 + v) ^ (-r)) ≤ ENNReal.ofReal ((1 + L) ^ (1 - r) / (1 - r)) := by
  have hcont : ContinuousOn (fun v : ℝ => (1 + v) ^ (-r)) (Icc 0 L) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun v hv => ?_
    left; have := hv.1; show (1:ℝ) + v ≠ 0; linarith
  have hint : IntegrableOn (fun v : ℝ => (1 + v) ^ (-r)) (Icc 0 L) := hcont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Icc).mpr
    (ae_of_all _ fun v hv => Real.rpow_nonneg (by linarith [hv.1]) _))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  have hder : ∀ v ∈ uIcc 0 L, HasDerivAt (fun v : ℝ => (1 + v) ^ (1 - r) / (1 - r)) ((1 + v) ^ (-r)) v := by
    intro v hv
    rw [uIcc_of_le hL] at hv
    have h1 : 0 < 1 + v := by linarith [hv.1]
    have := (((hasDerivAt_id v).const_add 1).rpow_const (p := 1 - r) (Or.inl h1.ne')).div_const (1 - r)
    refine this.congr_deriv ?_
    simp only [id]
    rw [show 1 - r - 1 = -r by ring]
    field_simp [show (1 - r) ≠ 0 by linarith]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hint)]
  have : 0 ≤ (1 + 0) ^ (1 - r) / (1 - r) := by
    apply div_nonneg (Real.rpow_nonneg (by norm_num) _); linarith
  linarith

lemma wint_shift (r a L : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) :
    ∫⁻ A in Icc a (a + L), ENNReal.ofReal ((1 + (A - a)) ^ (-r)) ≤
      ENNReal.ofReal ((1 + L) ^ (1 - r) / (1 - r)) := by
  refine le_trans (le_of_eq ?_) (wint r L hr0 hr1 hL)
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_right_eq_self (μ := volume) _ a]
  congr 1; funext v
  simp only [indicator, mem_Icc]
  rw [show v + a - a = v by ring]
  by_cases h : 0 ≤ v ∧ v ≤ L
  · rw [if_pos ⟨by linarith [h.1], by linarith [h.2]⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩), if_neg h]

/-- the averaged weight -/
lemma avg_weight (r c B s : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    ∫⁻ A in Icc B (2 * B), (Icc (-A) A).indicator
        (fun _ => ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r))) s ≤
      ENNReal.ofReal (c * ((1 + 2 * B) ^ (1 - r) / (1 - r))) := by
  have hpt : ∀ A, (Icc (-A) A).indicator (fun _ => ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r))) s =
      (Ici |s|).indicator (fun A => ENNReal.ofReal c * ENNReal.ofReal ((1 + (A - |s|)) ^ (-r))) A := by
    intro A
    simp only [indicator, mem_Icc, mem_Ici, ← abs_le]
    split_ifs <;> first | rfl | (rw [ENNReal.ofReal_mul hc])
  simp_rw [hpt]
  rw [← lintegral_indicator measurableSet_Icc]
  calc ∫⁻ A, (Icc B (2 * B)).indicator (fun A => (Ici |s|).indicator
          (fun A => ENNReal.ofReal c * ENNReal.ofReal ((1 + (A - |s|)) ^ (-r))) A) A
      ≤ ∫⁻ A, (Icc |s| (|s| + 2 * B)).indicator
          (fun A => ENNReal.ofReal c * ENNReal.ofReal ((1 + (A - |s|)) ^ (-r))) A := by
        refine lintegral_mono fun A => ?_
        rw [Set.indicator_indicator]
        refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) A
        intro A hA
        exact ⟨hA.2, by linarith [hA.1.2, abs_nonneg s]⟩
    _ = ENNReal.ofReal c * ∫⁻ A in Icc |s| (|s| + 2 * B), ENNReal.ofReal ((1 + (A - |s|)) ^ (-r)) := by
        rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal ((1 + 2 * B) ^ (1 - r) / (1 - r)) := by
        gcongr; exact wint_shift r |s| (2 * B) hr0 hr1 (by linarith)
    _ = _ := (ENNReal.ofReal_mul hc).symm

lemma avg_gen (G : ℝ → ENNReal) (hG : Measurable G) (r c B : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hB : 0 ≤ B) :
    ∫⁻ A in Icc B (2 * B), ∫⁻ s in Icc (-A) A, ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r)) * G s ≤
      ENNReal.ofReal (c * ((1 + 2 * B) ^ (1 - r) / (1 - r))) * ∫⁻ s in Icc (-(2 * B)) (2 * B), G s := by
  set H : ℝ → ℝ → ENNReal := fun A s =>
    (Icc (-A) A).indicator (fun _ => ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r))) s * G s
  have hHm : Measurable (Function.uncurry H) := by
    have e : Function.uncurry H = fun p : ℝ × ℝ =>
        (if -p.1 ≤ p.2 ∧ p.2 ≤ p.1 then ENNReal.ofReal (c * (1 + (p.1 - |p.2|)) ^ (-r)) else 0) * G p.2 := by
      funext p; simp [H, Function.uncurry, indicator, mem_Icc]
    rw [e]
    refine Measurable.mul ?_ (hG.comp measurable_snd)
    refine Measurable.ite ((measurableSet_le measurable_fst.neg measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) ?_ measurable_const
    exact (measurable_const.mul ((measurable_const.add (measurable_fst.sub measurable_snd.abs)).pow_const _)).ennreal_ofReal
  have step1 : ∀ A ∈ Icc B (2 * B), ∫⁻ s in Icc (-A) A, ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r)) * G s =
      ∫⁻ s in Icc (-(2 * B)) (2 * B), H A s := by
    intro A hA
    have hsub : Icc (-A) A ⊆ Icc (-(2 * B)) (2 * B) := Icc_subset_Icc (by linarith [hA.2]) hA.2
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext s
    simp only [H, indicator]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h2 (hsub h1)) | simp
  calc _ = ∫⁻ A in Icc B (2 * B), ∫⁻ s in Icc (-(2 * B)) (2 * B), H A s :=
        setLIntegral_congr_fun measurableSet_Icc step1
    _ = ∫⁻ s in Icc (-(2 * B)) (2 * B), ∫⁻ A in Icc B (2 * B), H A s :=
        lintegral_lintegral_swap hHm.aemeasurable
    _ ≤ ∫⁻ s in Icc (-(2 * B)) (2 * B), ENNReal.ofReal (c * ((1 + 2 * B) ^ (1 - r) / (1 - r))) * G s := by
        refine lintegral_mono fun s => ?_
        have hm : Measurable fun A => (Icc (-A) A).indicator
            (fun _ => ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r))) s := by
          have e : (fun A => (Icc (-A) A).indicator
              (fun _ => ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r))) s) = fun A =>
              if -A ≤ s ∧ s ≤ A then ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r)) else 0 := by
            funext A; simp [indicator, mem_Icc]
          rw [e]
          refine Measurable.ite ((measurableSet_le measurable_id.neg measurable_const).inter
            (measurableSet_le measurable_const measurable_id)) ?_ measurable_const
          exact (measurable_const.mul ((measurable_const.add (measurable_id.sub measurable_const)).pow_const _)).ennreal_ofReal
        simp only [H]
        rw [lintegral_mul_const _ hm]
        gcongr
        exact avg_weight r c B s hr0 hr1 hc hB
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma inner_meas (G : ℝ → ENNReal) (hG : Measurable G) (r c : ℝ) :
    Measurable fun A => ∫⁻ s in Icc (-A) A, ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r)) * G s := by
  have e : (fun A => ∫⁻ s in Icc (-A) A, ENNReal.ofReal (c * (1 + (A - |s|)) ^ (-r)) * G s) =
      fun A => ∫⁻ s, (fun p : ℝ × ℝ =>
        (if -p.1 ≤ p.2 ∧ p.2 ≤ p.1 then ENNReal.ofReal (c * (1 + (p.1 - |p.2|)) ^ (-r)) else 0) * G p.2) (A, s) := by
    funext A
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; funext s
    simp only [indicator, mem_Icc]
    split_ifs <;> simp
  rw [e]
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
        (if -p.1 ≤ p.2 ∧ p.2 ≤ p.1 then ENNReal.ofReal (c * (1 + (p.1 - |p.2|)) ^ (-r)) else 0) * G p.2) ?_
  refine Measurable.mul ?_ (hG.comp measurable_snd)
  refine Measurable.ite ((measurableSet_le measurable_fst.neg measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)) ?_ measurable_const
  exact (measurable_const.mul ((measurable_const.add (measurable_fst.sub measurable_snd.abs)).pow_const _)).ennreal_ofReal

end L32

end

-- ===== part E =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

def IE (f : ℝ → ℝ) (X : ℝ) : ENNReal := ∫⁻ t in Icc (-X) X, ENNReal.ofReal (f t ^ 2)
def U1 (f : ℝ → ℝ) (A : ℝ) : ENNReal := ∫⁻ s in (Icc (-A) A)ᶜ, LG f (Icc (-A) A) s ^ 2
def U2 (f : ℝ → ℝ) (A : ℝ) : ENNReal :=
  ∫⁻ s in Icc (-A) A, LG f (Icc (-A) A)ᶜ s * LG f (Icc (-A) A) s

lemma IE_mono (X Y : ℝ) (h : X ≤ Y) : IE f X ≤ IE f Y :=
  lintegral_mono_set (Icc_subset_Icc (by linarith) h)

lemma LQ_int (hfm : Measurable f) (S T : Set ℝ) :
    ∫⁻ s in S, LQ f T s ≤ ENNReal.ofReal 4 * ∫⁻ t in T, ENNReal.ofReal (f t ^ 2) := by
  have := swap_ker hfm (fun t => f t ^ 2) (hfm.pow_const 2) (fun t => sq_nonneg _) S T
  simp only [LQ] at this ⊢
  rw [this, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [mul_comm]; gcongr; exact LP_le S t

lemma avg_ineq (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (C ε B l : ℝ) (hC : 0 ≤ C) (hB : 0 < B) (hl : 0 < l)
    (hyp : ∀ A ∈ Icc B (2 * B), IE f A ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε) :
    ENNReal.ofReal B * IE f B ≤
      ENNReal.ofReal C * (ENNReal.ofReal (16 * ((1 + 2 * B) ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2))) * IE f (2 * B)) +
      ENNReal.ofReal C * (ENNReal.ofReal (4 * ((1 + 2 * B) ^ (1 - 1 / 4 : ℝ) / (1 - 1 / 4))) *
        (ENNReal.ofReal 4 * IE f (4 * B))) +
      ENNReal.ofReal B * (ENNReal.ofReal C * (ENNReal.ofReal (16 * l * M ^ 2) +
        ENNReal.ofReal (8 / l) * IE f (4 * B)) + ENNReal.ofReal ε) := by
  set G1 : ℝ → ENNReal := fun t => ENNReal.ofReal (f t ^ 2)
  set G2 : ℝ → ENNReal := LQ f (Icc (-(4 * B)) (4 * B))
  set K1 : ℝ → ENNReal := fun A =>
    ∫⁻ s in Icc (-A) A, ENNReal.ofReal (16 * (1 + (A - |s|)) ^ (-(1 / 2 : ℝ))) * G1 s
  set K2 : ℝ → ENNReal := fun A =>
    ∫⁻ s in Icc (-A) A, ENNReal.ofReal (4 * (1 + (A - |s|)) ^ (-(1 / 4 : ℝ))) * G2 s
  set R : ENNReal := ENNReal.ofReal C * (ENNReal.ofReal (16 * l * M ^ 2) +
        ENNReal.ofReal (8 / l) * IE f (4 * B)) + ENNReal.ofReal ε
  have hG1 : Measurable G1 := (hfm.pow_const 2).ennreal_ofReal
  have hG2 : Measurable G2 := LQ_meas hfm _
  have hK1 : Measurable K1 := inner_meas G1 hG1 (1 / 2) 16
  have hK2 : Measurable K2 := inner_meas G2 hG2 (1 / 4) 4
  have hpt : ∀ A ∈ Icc B (2 * B), IE f B ≤ ENNReal.ofReal C * K1 A + ENNReal.ofReal C * K2 A + R := by
    intro A hA
    have hA0 : 0 ≤ A := by linarith [hA.1]
    have h1 : U1 f A ≤ K1 A := by
      refine le_trans (U1_bound hfm hf0 A) (le_of_eq ?_)
      refine lintegral_congr fun t => ?_
      rw [mul_comm]; congr 2; ring
    have h2 : U2 f A ≤ K2 A + (ENNReal.ofReal (16 * l * M ^ 2) +
        ENNReal.ofReal (8 / l) * IE f (4 * B)) := by
      refine le_trans (U2_bound hfm hf0 M hM A B l hl hA0 hA.2) ?_
      gcongr
      exact IE_mono A (4 * B) (by linarith [hA.2])
    calc IE f B ≤ IE f A := IE_mono B A hA.1
      _ ≤ _ := hyp A hA
      _ ≤ ENNReal.ofReal C * (K1 A + (K2 A + (ENNReal.ofReal (16 * l * M ^ 2) +
          ENNReal.ofReal (8 / l) * IE f (4 * B)))) + ENNReal.ofReal ε := by gcongr
      _ = _ := by simp only [R]; ring
  have hvol : volume (Icc B (2 * B)) = ENNReal.ofReal B := by
    rw [Real.volume_Icc]; congr 1; ring
  calc ENNReal.ofReal B * IE f B = ∫⁻ A in Icc B (2 * B), IE f B := by
        rw [setLIntegral_const, hvol, mul_comm]
    _ ≤ ∫⁻ A in Icc B (2 * B), (ENNReal.ofReal C * K1 A + ENNReal.ofReal C * K2 A + R) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal C * (∫⁻ A in Icc B (2 * B), K1 A) +
          ENNReal.ofReal C * (∫⁻ A in Icc B (2 * B), K2 A) + ENNReal.ofReal B * R := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (hK1.const_mul _),
          lintegral_const_mul _ hK1, lintegral_const_mul _ hK2, setLIntegral_const, hvol, mul_comm R]
    _ ≤ _ := by
        gcongr
        · exact avg_gen G1 hG1 (1 / 2) 16 B (by norm_num) (by norm_num) (by norm_num) hB.le
        · refine le_trans (avg_gen G2 hG2 (1 / 4) 4 B (by norm_num) (by norm_num) (by norm_num) hB.le) ?_
          gcongr
          exact LQ_int hfm _ _

end L32

end

-- ===== part F =====

open Filter Topology

noncomputable section
namespace L32

/-- one bootstrap step -/
lemma iter_step (I : ℝ → ℝ) (hmono : Monotone I) (a b ε B0 L γ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hB0 : 1 ≤ B0) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hrec : ∀ B, B0 ≤ B → ∀ l, 0 < l → I B ≤ a * (1 + B) ^ (-(1 / 4 : ℝ)) * I (4 * B) + b * (l + I (4 * B) / l) + ε)
    (hI0 : ∀ X, 0 ≤ I X) (hLpos : 0 < L)
    (hBig : ∀ B, B0 ≤ B → 16 * a ≤ (1 + B) ^ (3 / 16 : ℝ))
    (hLb : 20 * b ≤ Real.sqrt L) (hLe : 4 * ε ≤ L) (hLs : I B0 ≤ L)
    (hP : ∀ X, 0 ≤ X → I X ≤ L * (1 + X) ^ γ) :
    ∀ X, 0 ≤ X → I X ≤ L * (1 + X) ^ (15 / 16 * γ) := by
  have hL0 : 0 ≤ L := hLpos.le
  intro X hX
  have hx1 : 1 ≤ 1 + X := by linarith
  by_cases hXB : X < B0
  · calc I X ≤ I B0 := hmono hXB.le
      _ ≤ L := hLs
      _ = L * 1 := by ring
      _ ≤ L * (1 + X) ^ (15 / 16 * γ) := by
          gcongr; exact Real.one_le_rpow hx1 (by positivity)
  push Not at hXB
  set x := 1 + X with hxdef
  set g' := 15 / 16 * γ
  have hx0 : 0 < x := by linarith
  have h4 : I (4 * X) ≤ 4 * L * x ^ γ := by
    calc I (4 * X) ≤ L * (1 + 4 * X) ^ γ := hP _ (by linarith)
      _ ≤ L * (4 * x) ^ γ := by gcongr; linarith
      _ = L * (4 ^ γ * x ^ γ) := by rw [Real.mul_rpow (by norm_num) hx0.le]
      _ ≤ L * (4 * x ^ γ) := by
          gcongr
          calc (4:ℝ) ^ γ ≤ 4 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
            _ = 4 := Real.rpow_one 4
      _ = 4 * L * x ^ γ := by ring
  have hI4 := hI0 (4 * X)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hxg2 : 0 < x ^ (γ / 2) := Real.rpow_pos_of_pos hx0 _
  set l := Real.sqrt L * x ^ (γ / 2) with hl
  have hlpos : 0 < l := mul_pos hsL hxg2
  have hrec' := hrec X hXB l hlpos
  -- exponent facts
  have e1 : x ^ (-(1 / 4 : ℝ)) * x ^ γ = x ^ g' * x ^ (γ / 16 - 1 / 4) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; simp only [g']; ring
  have e2 : x ^ (γ / 16 - 1 / 4) ≤ x ^ (-(3 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e3 : x ^ (-(3 / 16 : ℝ)) * x ^ (3 / 16 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hbig := hBig X hXB
  have hx316 : 0 < x ^ (3 / 16 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hxg' : 1 ≤ x ^ g' := Real.one_le_rpow hx1 (by positivity)
  have hxg2' : x ^ (γ / 2) ≤ x ^ g' := Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [g']; linarith)
  have hm316 : 0 ≤ x ^ (-(3 / 16 : ℝ)) := (Real.rpow_pos_of_pos hx0 _).le
  have hxg : x ^ γ = x ^ (γ / 2) * x ^ (γ / 2) := by rw [← Real.rpow_add hx0]; ring_nf
  -- term A
  have tA : a * x ^ (-(1 / 4 : ℝ)) * I (4 * X) ≤ L / 4 * x ^ g' := by
    have h4a : 4 * a * x ^ (-(3 / 16 : ℝ)) ≤ 1 / 4 := by
      have : 4 * a * x ^ (-(3 / 16 : ℝ)) * x ^ (3 / 16 : ℝ) = 4 * a := by rw [mul_assoc, e3, mul_one]
      nlinarith
    calc a * x ^ (-(1 / 4 : ℝ)) * I (4 * X) ≤ a * x ^ (-(1 / 4 : ℝ)) * (4 * L * x ^ γ) := by
          gcongr
      _ = 4 * a * L * (x ^ (-(1 / 4 : ℝ)) * x ^ γ) := by ring
      _ = 4 * a * L * (x ^ g' * x ^ (γ / 16 - 1 / 4)) := by rw [e1]
      _ ≤ 4 * a * L * (x ^ g' * x ^ (-(3 / 16 : ℝ))) := by gcongr
      _ = L * x ^ g' * (4 * a * x ^ (-(3 / 16 : ℝ))) := by ring
      _ ≤ L * x ^ g' * (1 / 4) := by gcongr
      _ = L / 4 * x ^ g' := by ring
  -- term B
  have tB : b * (l + I (4 * X) / l) ≤ L / 4 * x ^ g' := by
    have hq : I (4 * X) / l ≤ 4 * Real.sqrt L * x ^ (γ / 2) := by
      rw [div_le_iff₀ hlpos]
      calc I (4 * X) ≤ 4 * L * x ^ γ := h4
        _ = 4 * Real.sqrt L * x ^ (γ / 2) * l := by
            rw [hl, hxg]; nth_rewrite 1 [← Real.mul_self_sqrt hL0]; ring
    calc b * (l + I (4 * X) / l) ≤ b * (Real.sqrt L * x ^ (γ / 2) + 4 * Real.sqrt L * x ^ (γ / 2)) := by
          gcongr
      _ = 5 * b * Real.sqrt L * x ^ (γ / 2) := by ring
      _ ≤ (Real.sqrt L / 4) * Real.sqrt L * x ^ (γ / 2) := by gcongr; linarith
      _ = L / 4 * x ^ (γ / 2) := by rw [mul_comm (Real.sqrt L / 4), ← mul_div_assoc,
            Real.mul_self_sqrt hL0]
      _ ≤ L / 4 * x ^ g' := by gcongr
  have tC : ε ≤ L / 4 * x ^ g' := by nlinarith
  have hpos : 0 ≤ L * x ^ g' := by positivity
  linarith

lemma iter_bounded (I : ℝ → ℝ) (hmono : Monotone I) (hI0 : ∀ X, 0 ≤ I X) (K0 : ℝ)
    (hlin : ∀ X, 0 ≤ X → I X ≤ K0 * (1 + X)) (a b ε B0 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hB0 : 1 ≤ B0)
    (hrec : ∀ B, B0 ≤ B → ∀ l, 0 < l → I B ≤ a * (1 + B) ^ (-(1 / 4 : ℝ)) * I (4 * B) + b * (l + I (4 * B) / l) + ε) :
    ∃ L, ∀ X, 0 ≤ X → I X ≤ L := by
  set Bs := max B0 ((16 * a + 1) ^ ((16 : ℝ) / 3))
  have hBs : B0 ≤ Bs := le_max_left _ _
  have hK0 : 0 ≤ K0 := by
    have := hlin 0 le_rfl; have := hI0 0; nlinarith
  set L := max (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)) + 1
  have hL1 : K0 * (1 + Bs) ≤ L := by
    have := le_max_left (K0 * (1 + Bs)) K0; have := le_max_left (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)); linarith
  have hL2 : K0 ≤ L := by
    have := le_max_right (K0 * (1 + Bs)) K0; have := le_max_left (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)); linarith
  have hL3 : (20 * b) ^ 2 ≤ L := by
    have := le_max_left ((20 * b) ^ 2) (4 * ε); have := le_max_right (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)); linarith
  have hL4 : 4 * ε ≤ L := by
    have := le_max_right ((20 * b) ^ 2) (4 * ε); have := le_max_right (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)); linarith
  have hLpos : 0 < L := by
    have := le_max_right (K0 * (1 + Bs)) K0; have := le_max_left (max (K0 * (1 + Bs)) K0) (max ((20 * b) ^ 2) (4 * ε)); linarith
  have hBig : ∀ B, Bs ≤ B → 16 * a ≤ (1 + B) ^ (3 / 16 : ℝ) := by
    intro B hB
    have h1 : (16 * a + 1) ^ ((16 : ℝ) / 3) ≤ 1 + B := by linarith [le_max_right B0 ((16 * a + 1) ^ ((16 : ℝ) / 3))]
    have h2 : ((16 * a + 1) ^ ((16 : ℝ) / 3)) ^ (3 / 16 : ℝ) ≤ (1 + B) ^ (3 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith
  have hsq : 20 * b ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL3
  have hLs : I Bs ≤ L := le_trans (hlin Bs (by linarith)) hL1
  have hrec' : ∀ B, Bs ≤ B → ∀ l, 0 < l →
      I B ≤ a * (1 + B) ^ (-(1 / 4 : ℝ)) * I (4 * B) + b * (l + I (4 * B) / l) + ε :=
    fun B hB => hrec B (le_trans hBs hB)
  have hall : ∀ n : ℕ, ∀ X, 0 ≤ X → I X ≤ L * (1 + X) ^ ((15 / 16 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro X hX
      simp only [pow_zero, Real.rpow_one]
      exact le_trans (hlin X hX) (by gcongr)
    | succ n ih =>
      have := iter_step I hmono a b ε Bs L ((15 / 16 : ℝ) ^ n) ha hb hε (le_trans hB0 hBs)
        (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hrec' hI0 hLpos hBig hsq hL4 hLs ih
      intro X hX
      rw [pow_succ']
      exact this X hX
  refine ⟨L, fun X hX => ?_⟩
  have hx : 0 < 1 + X := by linarith
  have ht : Tendsto (fun n : ℕ => L * (1 + X) ^ ((15 / 16 : ℝ) ^ n)) atTop (𝓝 (L * (1 + X) ^ (0 : ℝ))) := by
    refine Tendsto.const_mul L ?_
    exact ((Real.continuousAt_const_rpow hx.ne').tendsto).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [Real.rpow_zero, mul_one] at ht
  exact ge_of_tendsto' ht fun n => hall n X hX

end L32

end

-- ===== part G =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

lemma ofReal_int_le {μ : Measure ℝ} (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

lemma LG_ne_top (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (T : Set ℝ) (s : ℝ) :
    LG f T s ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (LP_le T s))) (LG_le_M hf0 M hM T s)

lemma GA_eq (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (T : Set ℝ) (s : ℝ) :
    ∫ t in T, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t = (LG f T s).toReal := by
  show ∫ t in T, ph (s - t) * f t = _
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => ph (s - t) * f t)
    (ae_of_all _ fun t => mul_nonneg (ph_pos _).le (hf0 t))
    (((ph_meas.comp (measurable_const.sub measurable_id)).mul hfm).aestronglyMeasurable)]
  rfl

lemma Ginf_sub (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (A s : ℝ) :
    (∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t) -
      ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t = (LG f (Icc (-A) A)ᶜ s).toReal := by
  have h1 : ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t = (LG f univ s).toReal := by
    rw [← GA_eq hfm hf0 univ s, Measure.restrict_univ]
  have hsplit : LG f univ s = LG f (Icc (-A) A) s + LG f (Icc (-A) A)ᶜ s := by
    unfold LG; rw [Measure.restrict_univ, lintegral_add_compl _ measurableSet_Icc]
  rw [h1, GA_eq hfm hf0, hsplit,
    ENNReal.toReal_add (LG_ne_top hf0 M hM _ s) (LG_ne_top hf0 M hM _ s)]
  ring

lemma IE_ne_top (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (X : ℝ) : IE f X ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ t in Icc (-X) X, ENNReal.ofReal (M ^ 2)) ?_ ?_
  · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  · exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 t) (hM t) 2)

lemma IE_eq (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (X : ℝ) :
    IE f X = ENNReal.ofReal (∫ t in Icc (-X) X, f t ^ 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _)
    (hfm.pow_const 2).aestronglyMeasurable]
  exact (ENNReal.ofReal_toReal (IE_ne_top hf0 M hM X)).symm

lemma hyp_conv (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (C ε A : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∫ t in Icc (-A) A, f t ^ 2 ≤
        C * (∫ s in (Icc (-A) A)ᶜ,
            (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t) ^ 2) +
        C * (∫ s in Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t) -
              ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t) *
            ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * f t) + ε) :
    IE f A ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε := by
  simp only [Ginf_sub hfm hf0 M hM] at h
  simp only [GA_eq hfm hf0] at h
  set X1 := ∫ s in (Icc (-A) A)ᶜ, (LG f (Icc (-A) A) s).toReal ^ 2
  set X2 := ∫ s in Icc (-A) A, (LG f (Icc (-A) A)ᶜ s).toReal * (LG f (Icc (-A) A) s).toReal
  have hX1 : 0 ≤ X1 := integral_nonneg fun s => sq_nonneg _
  have hX2 : 0 ≤ X2 := integral_nonneg fun s => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h1 : ENNReal.ofReal X1 ≤ U1 f A := by
    refine le_trans (ofReal_int_le _ fun s => sq_nonneg _) (le_of_eq ?_)
    refine lintegral_congr fun s => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (LG_ne_top hf0 M hM _ s)]
  have h2 : ENNReal.ofReal X2 ≤ U2 f A := by
    refine le_trans (ofReal_int_le _ fun s => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (le_of_eq ?_)
    refine lintegral_congr fun s => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (LG_ne_top hf0 M hM _ s),
      ENNReal.ofReal_toReal (LG_ne_top hf0 M hM _ s)]
  rw [IE_eq hfm hf0 M hM]
  calc ENNReal.ofReal (∫ t in Icc (-A) A, f t ^ 2) ≤ ENNReal.ofReal (C * X1 + C * X2 + ε) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal C * ENNReal.ofReal X1 + ENNReal.ofReal C * ENNReal.ofReal X2 + ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC]
    _ ≤ _ := by rw [mul_add]; gcongr

lemma IE_toReal_nonneg (X : ℝ) : 0 ≤ (IE f X).toReal := ENNReal.toReal_nonneg

lemma rec_real (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hyp : ∀ A, A0 < A → IE f A ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε) :
    ∀ B, max 1 (A0 + 1) ≤ B → ∀ l, 0 < l →
      (IE f B).toReal ≤ (214 * C) * (1 + B) ^ (-(1 / 4 : ℝ)) * (IE f (4 * B)).toReal +
        (16 * C * (M ^ 2 + 1)) * (l + (IE f (4 * B)).toReal / l) + ε := by
  intro B hB l hl
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hBA : A0 < B := by linarith [le_max_right 1 (A0 + 1)]
  have hBpos : 0 < B := by linarith
  have h := avg_ineq hfm hf0 M hM C ε B l hC hBpos hl (fun A hA => hyp A (by linarith [hA.1]))
  set I1 := (IE f B).toReal
  set I2 := (IE f (2 * B)).toReal
  set I4 := (IE f (4 * B)).toReal
  have hI1 : 0 ≤ I1 := ENNReal.toReal_nonneg
  have hI2 : 0 ≤ I2 := ENNReal.toReal_nonneg
  have hI4 : 0 ≤ I4 := ENNReal.toReal_nonneg
  have h24 : I2 ≤ I4 := ENNReal.toReal_mono (IE_ne_top hf0 M hM _) (IE_mono _ _ (by linarith))
  rw [← ENNReal.ofReal_toReal (IE_ne_top hf0 M hM B), ← ENNReal.ofReal_toReal (IE_ne_top hf0 M hM (2 * B)),
    ← ENNReal.ofReal_toReal (IE_ne_top hf0 M hM (4 * B))] at h
  set y := (1 + 2 * B) ^ (1 - 1 / 4 : ℝ)
  set z := (1 + 2 * B) ^ (1 - 1 / 2 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg (by linarith) _
  have hz : 0 ≤ z := Real.rpow_nonneg (by linarith) _
  have hzy : z ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e : ENNReal.ofReal C * (ENNReal.ofReal (16 * (z / (1 - 1 / 2))) * ENNReal.ofReal I2) +
      ENNReal.ofReal C * (ENNReal.ofReal (4 * (y / (1 - 1 / 4))) * (ENNReal.ofReal 4 * ENNReal.ofReal I4)) +
      ENNReal.ofReal B * (ENNReal.ofReal C * (ENNReal.ofReal (16 * l * M ^ 2) +
        ENNReal.ofReal (8 / l) * ENNReal.ofReal I4) + ENNReal.ofReal ε) =
      ENNReal.ofReal (C * ((16 * (z / (1 - 1 / 2))) * I2) + C * ((4 * (y / (1 - 1 / 4))) * (4 * I4)) +
        B * (C * (16 * l * M ^ 2 + 8 / l * I4) + ε)) := by
    have hz2 : 0 ≤ 16 * (z / (1 - 1 / 2)) := by positivity
    have hy2 : 0 ≤ 4 * (y / (1 - 1 / 4)) := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hz2, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hy2,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul hBpos.le,
      ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 8 / l),
      ENNReal.ofReal_mul (p := 4) (q := I4) (by norm_num)]
  rw [e, ← ENNReal.ofReal_mul hBpos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  -- real algebra
  have hyB : y / B ≤ 4 * (1 + B) ^ (-(1 / 4 : ℝ)) := by
    have h1 : y ≤ 2 * (1 + B) ^ (3 / 4 : ℝ) := by
      calc y ≤ (2 * (1 + B)) ^ (1 - 1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 ^ (3 / 4 : ℝ) * (1 + B) ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]; norm_num
        _ ≤ 2 * (1 + B) ^ (3 / 4 : ℝ) := by
            gcongr
            calc (2:ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have h2 : (1 + B) ^ (3 / 4 : ℝ) = (1 + B) * (1 + B) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
    rw [div_le_iff₀ hBpos]
    have h3 : 0 ≤ (1 + B) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hmain : B * I1 ≤ C * (160 / 3) * y * I4 + B * (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε) := by
    have : C * ((16 * (z / (1 - 1 / 2))) * I2) ≤ C * (32 * y * I4) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have : 16 * (z / (1 - 1 / 2)) = 32 * z := by ring
      rw [this]; gcongr
    have e2 : C * ((4 * (y / (1 - 1 / 4))) * (4 * I4)) = C * (64 / 3) * y * I4 := by ring
    have e3 : B * (C * (16 * l * M ^ 2 + 8 / l * I4) + ε) = B * (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε) := by
      ring
    nlinarith
  have hdiv : I1 ≤ C * (160 / 3) * (y / B) * I4 + (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε) := by
    have key : B * I1 ≤ B * (C * (160 / 3) * (y / B) * I4 + (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε)) := by
      have e4 : B * (C * (160 / 3) * (y / B) * I4 + (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε)) =
          C * (160 / 3) * y * I4 + B * (16 * C * M ^ 2 * l + 8 * C * I4 / l + ε) := by
        field_simp
      rw [e4]; exact hmain
    exact le_of_mul_le_mul_left key hBpos
  have hCa : C * (160 / 3) * (y / B) * I4 ≤ 214 * C * (1 + B) ^ (-(1 / 4 : ℝ)) * I4 := by
    have h3 : 0 ≤ (1 + B) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc C * (160 / 3) * (y / B) * I4 ≤ C * (160 / 3) * (4 * (1 + B) ^ (-(1 / 4 : ℝ))) * I4 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC h3) hI4]
  have hb1 : 16 * C * M ^ 2 * l ≤ 16 * C * (M ^ 2 + 1) * l := by nlinarith
  have hb2 : 8 * C * I4 / l ≤ 16 * C * (M ^ 2 + 1) * (I4 / l) := by
    rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg M]
  nlinarith

end L32

end

-- ===== part H =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

lemma tendsto_W1 (hfm : Measurable f) (hfin : ∫⁻ t, ENNReal.ofReal (f t ^ 2) ≠ ⊤) :
    Tendsto (fun A : ℝ => ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2) *
      ENNReal.ofReal (4 * (4 * (1 + (A - |t|)) ^ (-(1 / 2 : ℝ))))) atTop (𝓝 0) := by
  have hmq : Measurable fun t => ENNReal.ofReal (f t ^ 2) := (hfm.pow_const 2).ennreal_ofReal
  simp_rw [← lintegral_indicator measurableSet_Icc]
  have h0 : (0 : ENNReal) = ∫⁻ _t : ℝ, (0 : ENNReal) := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun t => ENNReal.ofReal (f t ^ 2) * ENNReal.ofReal 16)
    (Eventually.of_forall fun A => ?_) (Eventually.of_forall fun A => ae_of_all _ fun t => ?_) ?_
    (ae_of_all _ fun t => ?_)
  · refine Measurable.indicator (hmq.mul ?_) measurableSet_Icc
    apply Measurable.ennreal_ofReal
    have : Measurable fun t : ℝ => (1 + (A - |t|)) := measurable_const.add (measurable_const.sub measurable_id.abs)
    exact measurable_const.mul (measurable_const.mul (this.pow_const _))
  · simp only [indicator]
    split_ifs with h
    · gcongr
      have h1 : 1 ≤ 1 + (A - |t|) := by linarith [abs_le.mpr h]
      have : (1 + (A - |t|)) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      linarith
    · exact zero_le
  · rw [lintegral_mul_const _ hmq]; exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  · have hA : Tendsto (fun A : ℝ => 1 + (A - |t|)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + |t|, fun A hA => by linarith⟩
    have hr : Tendsto (fun A : ℝ => (1 + (A - |t|)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp hA
    have hr2 : Tendsto (fun A : ℝ => ENNReal.ofReal (4 * (4 * (1 + (A - |t|)) ^ (-(1 / 2 : ℝ))))) atTop (𝓝 0) := by
      have h44 := (hr.const_mul 4).const_mul 4
      rw [mul_zero, mul_zero] at h44
      have := (ENNReal.continuous_ofReal.tendsto 0).comp h44
      rw [ENNReal.ofReal_zero] at this
      exact this
    have hr3 := ENNReal.Tendsto.const_mul hr2 (Or.inr (ENNReal.ofReal_ne_top (r := f t ^ 2)))
    rw [mul_zero] at hr3
    refine hr3.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    simp only [indicator, mem_Icc]
    rw [if_pos (abs_le.mp hA)]

lemma tendsto_tail (hfm : Measurable f) (hfin : ∫⁻ t, ENNReal.ofReal (f t ^ 2) ≠ ⊤) :
    Tendsto (fun A : ℝ => ∫⁻ t in (Icc (-A) A)ᶜ, ENNReal.ofReal (f t ^ 2)) atTop (𝓝 0) := by
  have hmq : Measurable fun t => ENNReal.ofReal (f t ^ 2) := (hfm.pow_const 2).ennreal_ofReal
  simp_rw [← lintegral_indicator measurableSet_Icc.compl]
  have h0 : (0 : ENNReal) = ∫⁻ _t : ℝ, (0 : ENNReal) := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun t => ENNReal.ofReal (f t ^ 2))
    (Eventually.of_forall fun A => hmq.indicator measurableSet_Icc.compl)
    (Eventually.of_forall fun A => ae_of_all _ fun t => indicator_le_self _ _ _) hfin
    (ae_of_all _ fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |t|] with A hA
  simp only [indicator, mem_compl_iff, mem_Icc]
  rw [if_neg (not_not.mpr (abs_le.mp hA))]

end L32

end

-- ===== part I =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

lemma LG_meas (hfm : Measurable f) (T : Set ℝ) : Measurable (LG f T) :=
  (meas_ker f hfm).lintegral_prod_right' (ν := volume.restrict T)

lemma amgm_enn (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (k : ℝ) (hk : 0 < k) :
    a * b ≤ ENNReal.ofReal k * a ^ 2 + ENNReal.ofReal (1 / k) * b ^ 2 := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  set x := a.toReal; set y := b.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : 0 ≤ ((k * x - y) ^ 2 + k * x * y) / k := by positivity
  have e : ((k * x - y) ^ 2 + k * x * y) / k = k * x ^ 2 + 1 / k * y ^ 2 - x * y := by
    field_simp; ring
  linarith

lemma U2_le (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (k : ℝ) (hk : 0 < k) (A : ℝ) :
    U2 f A ≤ ENNReal.ofReal k * (ENNReal.ofReal 16 * ∫⁻ t in (Icc (-A) A)ᶜ, ENNReal.ofReal (f t ^ 2)) +
      ENNReal.ofReal (1 / k) * (ENNReal.ofReal 16 * IE f A) := by
  let T := Icc (-A) A
  show U2 f A ≤ ENNReal.ofReal k * (ENNReal.ofReal 16 * ∫⁻ t in Tᶜ, ENNReal.ofReal (f t ^ 2)) +
      ENNReal.ofReal (1 / k) * (ENNReal.ofReal 16 * IE f A)
  have hm1 : Measurable fun s => ENNReal.ofReal k * LG f Tᶜ s ^ 2 := ((LG_meas hfm _).pow_const 2).const_mul _
  calc U2 f A ≤ ∫⁻ s in T, (ENNReal.ofReal k * LG f Tᶜ s ^ 2 + ENNReal.ofReal (1 / k) * LG f T s ^ 2) :=
        lintegral_mono fun s => amgm_enn _ _ (LG_ne_top hf0 M hM _ s) (LG_ne_top hf0 M hM _ s) k hk
    _ = ENNReal.ofReal k * (∫⁻ s in T, LG f Tᶜ s ^ 2) + ENNReal.ofReal (1 / k) * ∫⁻ s in T, LG f T s ^ 2 := by
        rw [lintegral_add_left hm1, lintegral_const_mul _ ((LG_meas hfm Tᶜ).pow_const 2),
          lintegral_const_mul _ ((LG_meas hfm T).pow_const 2)]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
        · calc ∫⁻ s in T, LG f Tᶜ s ^ 2 ≤ ∫⁻ s in univ, ENNReal.ofReal 4 * LQ f Tᶜ s := by
                refine le_trans (lintegral_mono_set (subset_univ _)) (lintegral_mono fun s => ?_)
                exact le_trans (LG_sq hfm hf0 _ s) (by gcongr; exact LP_le _ s)
            _ = ENNReal.ofReal 4 * ∫⁻ s in univ, LQ f Tᶜ s := lintegral_const_mul _ (LQ_meas hfm _)
            _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal 4 * ∫⁻ t in Tᶜ, ENNReal.ofReal (f t ^ 2)) := by
                gcongr; exact LQ_int hfm _ _
            _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        · calc ∫⁻ s in T, LG f T s ^ 2 ≤ ∫⁻ s in T, ENNReal.ofReal 4 * LQ f T s :=
                lintegral_mono fun s => le_trans (LG_sq hfm hf0 _ s) (by gcongr; exact LP_le _ s)
            _ = ENNReal.ofReal 4 * ∫⁻ s in T, LQ f T s := lintegral_const_mul _ (LQ_meas hfm _)
            _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal 4 * IE f A) := by gcongr; exact LQ_int hfm _ _
            _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma tot_eq (hfm : Measurable f) :
    ∫⁻ t, ENNReal.ofReal (f t ^ 2) = ⨆ n : ℕ, IE f n := by
  have hmq : Measurable fun t => ENNReal.ofReal (f t ^ 2) := (hfm.pow_const 2).ennreal_ofReal
  have hmono : Monotone fun (n : ℕ) => (Icc (-(n : ℝ)) n).indicator fun t => ENNReal.ofReal (f t ^ 2) := by
    intro m n hmn t
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact indicator_le_indicator_of_subset (Icc_subset_Icc (by linarith) hmn')
      (fun _ => (bot_le : (⊥ : ENNReal) ≤ _)) t
  have hsup : (fun t => ENNReal.ofReal (f t ^ 2)) =
      fun t => ⨆ n : ℕ, (Icc (-(n : ℝ)) n).indicator (fun t => ENNReal.ofReal (f t ^ 2)) t := by
    funext t
    refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ _)
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    refine le_iSup_of_le n (le_of_eq ?_)
    exact (indicator_of_mem (show t ∈ Icc (-(n:ℝ)) n from abs_le.mp hn) (fun t => ENNReal.ofReal (f t ^ 2))).symm
  conv_lhs => rw [hsup]
  rw [lintegral_iSup (fun n => hmq.indicator measurableSet_Icc) hmono]
  simp only [IE, lintegral_indicator measurableSet_Icc]

lemma IE_le_lin (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M) (X : ℝ) (hX : 0 ≤ X) :
    (IE f X).toReal ≤ 2 * M ^ 2 * (1 + X) := by
  have h : IE f X ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (X - -X) := by
    calc IE f X ≤ ∫⁻ t in Icc (-X) X, ENNReal.ofReal (M ^ 2) :=
          lintegral_mono fun t => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 t) (hM t) 2)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg M])] at this
  nlinarith [sq_nonneg M]

end L32

end

-- ===== part J =====

open MeasureTheory Set Filter Topology

noncomputable section
namespace L32

variable {f : ℝ → ℝ}

lemma tot_finite (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hyp : ∀ A, A0 < A → IE f A ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε) :
    ∫⁻ t, ENNReal.ofReal (f t ^ 2) ≠ ⊤ := by
  have hmono : Monotone fun X => (IE f X).toReal := fun X Y h =>
    ENNReal.toReal_mono (IE_ne_top hf0 M hM Y) (IE_mono X Y h)
  obtain ⟨L, hL⟩ := iter_bounded (fun X => (IE f X).toReal) hmono (fun X => ENNReal.toReal_nonneg)
    (2 * M ^ 2) (fun X hX => IE_le_lin hf0 M hM X hX) (214 * C) (16 * C * (M ^ 2 + 1)) ε
    (max 1 (A0 + 1)) (by positivity) (by positivity) hε (le_max_left _ _)
    (rec_real hfm hf0 M hM C ε A0 hC hε hyp)
  rw [tot_eq hfm]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := L)) (iSup_le fun n => ?_)
  rw [← ENNReal.ofReal_toReal (IE_ne_top hf0 M hM n)]
  exact ENNReal.ofReal_le_ofReal (hL n (Nat.cast_nonneg n))

lemma core (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hM : ∀ t, f t ≤ M)
    (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hyp : ∀ A, A0 < A → IE f A ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε) :
    ∫⁻ t, ENNReal.ofReal (f t ^ 2) ≠ ⊤ ∧ ∫⁻ t, ENNReal.ofReal (f t ^ 2) ≤ ENNReal.ofReal ε := by
  have hfin := tot_finite hfm hf0 M hM C ε A0 hC hε hyp
  refine ⟨hfin, ?_⟩
  set tot := ∫⁻ t, ENNReal.ofReal (f t ^ 2)
  have hIE_tot : ∀ A, IE f A ≤ tot := fun A => by
    unfold IE; exact le_trans (lintegral_mono_set (subset_univ _)) (by rw [Measure.restrict_univ])
  -- for each k > 0
  have hk : ∀ k : ℝ, 0 < k → tot ≤ ENNReal.ofReal C * (ENNReal.ofReal (1 / k) * (ENNReal.ofReal 16 * tot)) +
      ENNReal.ofReal ε := by
    intro k hk
    set g : ℝ → ENNReal := fun A => ENNReal.ofReal C * ((∫⁻ t in Icc (-A) A, ENNReal.ofReal (f t ^ 2) *
        ENNReal.ofReal (4 * (4 * (1 + (A - |t|)) ^ (-(1 / 2 : ℝ))))) +
        (ENNReal.ofReal k * (ENNReal.ofReal 16 * ∫⁻ t in (Icc (-A) A)ᶜ, ENNReal.ofReal (f t ^ 2)) +
        ENNReal.ofReal (1 / k) * (ENNReal.ofReal 16 * tot))) + ENNReal.ofReal ε
    have hg : Tendsto g atTop (𝓝 (ENNReal.ofReal C * (0 + (ENNReal.ofReal k * (ENNReal.ofReal 16 * 0) +
        ENNReal.ofReal (1 / k) * (ENNReal.ofReal 16 * tot))) + ENNReal.ofReal ε)) := by
      refine Tendsto.add (ENNReal.Tendsto.const_mul (Tendsto.add (tendsto_W1 hfm hfin)
        (Tendsto.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (tendsto_tail hfm hfin)
          (Or.inr ENNReal.ofReal_ne_top)) (Or.inr ENNReal.ofReal_ne_top)) tendsto_const_nhds))
        (Or.inr ENNReal.ofReal_ne_top)) tendsto_const_nhds
    simp only [mul_zero, zero_add] at hg
    refine (tot_eq hfm).trans_le (iSup_le fun n => ?_)
    refine ge_of_tendsto hg ?_
    filter_upwards [eventually_ge_atTop (max (n : ℝ) (A0 + 1))] with A hA
    have hnA : (n : ℝ) ≤ A := le_trans (le_max_left _ _) hA
    calc IE f n ≤ IE f A := IE_mono _ _ hnA
      _ ≤ ENNReal.ofReal C * (U1 f A + U2 f A) + ENNReal.ofReal ε :=
          hyp A (by linarith [le_max_right (n : ℝ) (A0 + 1)])
      _ ≤ g A := by
          simp only [g]
          gcongr
          · exact U1_bound hfm hf0 A
          · exact le_trans (U2_le hfm hf0 M hM k hk A) (by gcongr; exact hIE_tot A)
  have htot : tot = ENNReal.ofReal tot.toReal := (ENNReal.ofReal_toReal hfin).symm
  set T := tot.toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  rw [htot]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h := hk ((16 * C * T + 1) / δ) (by positivity)
  rw [htot, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) hε,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have e : C * (1 / ((16 * C * T + 1) / δ) * (16 * T)) = δ * (16 * C * T / (16 * C * T + 1)) := by
    field_simp
    try ring
  have h2 : 16 * C * T / (16 * C * T + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith

end L32

end

open RoughSurfaceScattering

open MeasureTheory Set Filter Topology

theorem solution (F : ℝ → ℂ) (hFm : AEStronglyMeasurable F volume) (M : ℝ)
    (hFM : ∀ t, ‖F t‖ ≤ M) (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hA0 : 0 ≤ A0)
    (hineq : ∀ A : ℝ, A0 < A →
      ∫ t in Set.Icc (-A) A, ‖F t‖ ^ 2 ≤
        C * (∫ s in (Set.Icc (-A) A)ᶜ,
            (∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) ^ 2) +
        C * (∫ s in Set.Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) -
              ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) *
            ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) + ε) :
    Integrable (fun t => ‖F t‖ ^ 2) volume ∧ ∫ t, ‖F t‖ ^ 2 ≤ ε := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hFM 0)
  set g := hFm.mk F
  have hg : Measurable g := hFm.stronglyMeasurable_mk.measurable
  set g' : ℝ → ℂ := fun t => if ‖g t‖ ≤ M then g t else 0
  have hg' : Measurable g' :=
    Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have hFg' : F =ᵐ[volume] g' := by
    filter_upwards [hFm.ae_eq_mk] with t ht
    have h1 : ‖g t‖ ≤ M := by rw [show g t = F t from ht.symm]; exact hFM t
    simp only [g', if_pos h1]; exact ht
  set f : ℝ → ℝ := fun t => ‖g' t‖
  have hfm : Measurable f := hg'.norm
  have hf0 : ∀ t, 0 ≤ f t := fun t => norm_nonneg _
  have hfM : ∀ t, f t ≤ M := fun t => by
    simp only [f, g']; split_ifs with h
    · exact h
    · simpa using hM0
  have hae : ∀ᵐ t ∂volume, ‖F t‖ = f t := by
    filter_upwards [hFg'] with t ht; simp [f, ht]
  have hS : ∀ (S : Set ℝ) (φ : ℝ → ℝ), ∫ t in S, φ t * ‖F t‖ = ∫ t in S, φ t * f t := fun S φ =>
    integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hae] with t ht; rw [ht]))
  have hV : ∀ (φ : ℝ → ℝ), ∫ t, φ t * ‖F t‖ = ∫ t, φ t * f t := fun φ =>
    integral_congr_ae (by filter_upwards [hae] with t ht; rw [ht])
  have hQ : ∀ (S : Set ℝ), ∫ t in S, ‖F t‖ ^ 2 = ∫ t in S, f t ^ 2 := fun S =>
    integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hae] with t ht; rw [ht]))
  have hyp : ∀ A, A0 < A → L32.IE f A ≤ ENNReal.ofReal C * (L32.U1 f A + L32.U2 f A) + ENNReal.ofReal ε := by
    intro A hA
    have h := hineq A hA
    simp only [hS, hV, hQ] at h
    exact L32.hyp_conv hfm hf0 M hfM C ε A hC hε h
  obtain ⟨hfin, hle⟩ := L32.core hfm hf0 M hfM C ε A0 hC hε hyp
  have hint : Integrable (fun t => f t ^ 2) volume := by
    refine ⟨(hfm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hfin
  have hae2 : (fun t => f t ^ 2) =ᵐ[volume] fun t => ‖F t‖ ^ 2 := by
    filter_upwards [hae] with t ht; rw [ht]
  refine ⟨hint.congr hae2, ?_⟩
  rw [← integral_congr_ae hae2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _)
    (hfm.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hε hle
