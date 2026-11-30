-- Prove2me | solution 1 for LL_Task580.starWeight_deriv_envelope
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T03:24:19.83772+00:00
-- url     : https://prove2.me/submissions/33cf035f-66d6-4d6c-8a81-3cce31b16015

import Mathlib
import Definitions.hex_87.hex_cd.Def_LL_Task580_mconv
import Definitions.hex_02.hex_a2.Def_LL_Task580_eta2
import Definitions.hex_2b.hex_a9.Def_LL_Task580_etaT2
import Definitions.hex_02.hex_ef.Def_LL_Task580_starWeight

namespace Sol_LL_Task580_env

open LL_Task580 MeasureTheory Set Filter Topology

/-- The derivative of `etaT2`. -/
noncomputable def swD (x : ℝ) : ℝ :=
  if 0 < x then (2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2) else 0

lemma sw_etaT2_pos {x : ℝ} (hx : 0 < x) : etaT2 x = x ^ 2 * Real.exp (-(x ^ 2) / 2) := by
  simp only [etaT2, if_pos hx]

lemma sw_hasDerivAt_smooth (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 * Real.exp (-(y ^ 2) / 2))
      ((2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2)) x := by
  have h := (hasDerivAt_pow 2 x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)
  refine h.congr_deriv ?_
  norm_num
  ring

lemma sw_etaT2_hasDerivAt (x : ℝ) : HasDerivAt etaT2 (swD x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hev : etaT2 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [etaT2, if_neg (not_lt.2 (le_of_lt (Set.mem_Iio.1 hy)))]
    rw [show swD x = 0 by simp only [swD, if_neg (not_lt.2 hx.le)]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst hx
    rw [show swD 0 = 0 by simp [swD], hasDerivAt_iff_isLittleO]
    have h0 : etaT2 0 = 0 := by simp [etaT2]
    have hO : (fun y : ℝ => etaT2 y) =O[𝓝 0] fun y => y ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun y => ?_))
      simp only [etaT2]
      split_ifs with hy
      · have he : Real.exp (-(y ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
        have he0 := Real.exp_pos (-(y ^ 2) / 2)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg y]
      · simp only [norm_zero]; positivity
    have := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
    simpa [h0] using this
  · have hev : etaT2 =ᶠ[𝓝 x] fun y => y ^ 2 * Real.exp (-(y ^ 2) / 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact sw_etaT2_pos hy
    rw [show swD x = (2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2) by simp only [swD, if_pos hx]]
    exact (sw_hasDerivAt_smooth x).congr_of_eventuallyEq hev

lemma sw_comp (y x : ℝ) : HasDerivAt (fun x => etaT2 (x / y)) (swD (x / y) * (1 / y)) x := by
  have h1 : HasDerivAt etaT2 (swD (x / y)) (x / y) := sw_etaT2_hasDerivAt (x / y)
  have h2 : HasDerivAt (fun x : ℝ => x / y) (1 / y) x := (hasDerivAt_id' x).div_const y
  exact h1.comp x h2

lemma sw_swD_abs (x : ℝ) : |swD x| ≤ 4 := by
  unfold swD
  split_ifs with hx
  · have hu : 0 ≤ x ^ 2 / 2 := by positivity
    have he := Real.quadratic_le_exp_of_nonneg hu
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, abs_mul,
      abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : |2 * x - x ^ 3| ≤ 2 * x + x ^ 3 := by
      rw [abs_le]; constructor <;> nlinarith [pow_pos hx 3]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 1)), sq_nonneg (x - 1)]
  · simp

lemma sw_etaT2_abs (x : ℝ) : |etaT2 x| ≤ 2 := by
  unfold etaT2
  split_ifs with hx
  · have he := Real.add_one_le_exp (x ^ 2 / 2)
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, abs_mul,
      abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      abs_of_nonneg (by positivity)]
    nlinarith
  · simp

lemma sw_eta2_zero {y : ℝ} (hy : y ∉ Icc (1 / 4 : ℝ) 1) : eta2 y = 0 := by
  unfold eta2
  split_ifs with h
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : Real.log 2 ≤ |Real.log (2 * y)| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · have hl : Real.log (2 * y) < Real.log (1 / 2) := Real.log_lt_log (by positivity) (by linarith)
        rw [one_div, Real.log_inv] at hl
        rw [abs_of_neg (by linarith)]
        linarith
      · have hl : Real.log 2 < Real.log (2 * y) := Real.log_lt_log (by norm_num) (by linarith)
        rw [abs_of_pos (by linarith)]
        linarith
    rw [max_eq_right (by linarith)]
    ring
  · rfl

lemma sw_eta2_abs (t : ℝ) : |eta2 t| ≤ 3 := by
  unfold eta2
  split_ifs
  · have hm0 : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hm0)]
    have hm : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_nonneg (by norm_num))
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  · simp

lemma sw_eta2_meas : Measurable eta2 := by
  unfold eta2
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_etaT2_meas : Measurable etaT2 := by
  unfold etaT2
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_swD_meas : Measurable swD := by
  unfold swD
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_mconv_hasDerivAt (x0 : ℝ) :
    HasDerivAt (mconv eta2 etaT2)
      (∫ y in Ioi (0 : ℝ), eta2 y * (swD (x0 / y) * (1 / y)) / y) x0 := by
  have hm1 := sw_eta2_meas
  have hm2 := sw_etaT2_meas
  have hm3 := sw_swD_meas
  set bnd : ℝ → ℝ := (Icc (1 / 4 : ℝ) 1).indicator (fun _ => (192 : ℝ)) with hbnd_def
  have hbnd : Integrable bnd ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc).restrict
  set bnd2 : ℝ → ℝ := (Icc (1 / 4 : ℝ) 1).indicator (fun _ => (24 : ℝ)) with hbnd2_def
  have hbnd2 : Integrable bnd2 ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc).restrict
  have hinv : ∀ y : ℝ, y ∈ Icc (1 / 4 : ℝ) 1 → 1 / y ≤ 4 := by
    intro y hy
    simp only [mem_Icc] at hy
    rw [div_le_iff₀ (by linarith)]; linarith
  have hF_int : Integrable (fun y => eta2 y * etaT2 (x0 / y) / y)
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    refine Integrable.mono' hbnd2
      ((by fun_prop : Measurable fun y => eta2 y * etaT2 (x0 / y) / y).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    simp only [mem_Ioi] at hy
    by_cases hyI : y ∈ Icc (1 / 4 : ℝ) 1
    · rw [hbnd2_def, indicator_of_mem hyI, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy,
        div_eq_mul_one_div _ y]
      have := hinv y hyI
      calc |eta2 y| * |etaT2 (x0 / y)| * (1 / y) ≤ 3 * 2 * 4 := by
            gcongr
            · exact sw_eta2_abs y
            · exact sw_etaT2_abs _
        _ = 24 := by norm_num
    · rw [hbnd2_def, indicator_of_notMem hyI, sw_eta2_zero hyI]
      simp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ).restrict (Ioi 0)) (s := univ) (x₀ := x0)
    (F := fun x y => eta2 y * etaT2 (x / y) / y)
    (F' := fun x y => eta2 y * (swD (x / y) * (1 / y)) / y) (bound := bnd)
    Filter.univ_mem
    (Eventually.of_forall (fun x =>
      (by fun_prop : Measurable fun y => eta2 y * etaT2 (x / y) / y).aestronglyMeasurable))
    hF_int
    ((by fun_prop : Measurable fun y => eta2 y * (swD (x0 / y) * (1 / y)) / y).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy x _ => by
      simp only [mem_Ioi] at hy
      by_cases hyI : y ∈ Icc (1 / 4 : ℝ) 1
      · rw [hbnd_def, indicator_of_mem hyI, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
          abs_of_pos (one_div_pos.2 hy), abs_of_pos hy, div_eq_mul_one_div _ y]
        have := hinv y hyI
        calc |eta2 y| * (|swD (x / y)| * (1 / y)) * (1 / y) ≤ 3 * (4 * 4) * 4 := by
              gcongr
              · exact sw_eta2_abs y
              · exact sw_swD_abs _
          _ = 192 := by norm_num
      · rw [hbnd_def, indicator_of_notMem hyI, sw_eta2_zero hyI]
        simp))
    hbnd
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun y _ x _ =>
      ((sw_comp y x).const_mul (eta2 y)).div_const y))
  exact key.2


/-! ### Closed form of the derivative integral -/

noncomputable def Iw (x : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), eta2 y * (swD (x / y) * (1 / y)) / y

lemma Iw_nonpos {x : ℝ} (hx : x ≤ 0) : Iw x = 0 := by
  unfold Iw
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun y hy => ?_)]
  · simp
  · simp only [mem_Ioi] at hy
    have : ¬ (0 < x / y) := not_lt.2 (div_nonpos_of_nonpos_of_nonneg hx hy.le)
    simp [swD, if_neg this]

lemma eta2_low {y : ℝ} (h1 : 1 / 4 ≤ y) (h2 : y ≤ 1 / 2) : eta2 y = 4 * Real.log (4 * y) := by
  have hy : 0 < y := by linarith
  unfold eta2
  rw [if_pos hy]
  have hl : Real.log (2 * y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have e : Real.log (4 * y) = Real.log 2 + Real.log (2 * y) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h4 : 0 ≤ Real.log (4 * y) := Real.log_nonneg (by linarith)
  rw [abs_of_nonpos hl, max_eq_left (by linarith)]
  linarith

lemma eta2_high {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 1) : eta2 y = -4 * Real.log y := by
  have hy : 0 < y := by linarith
  unfold eta2
  rw [if_pos hy]
  have hl : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  have e : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have h4 : Real.log y ≤ 0 := Real.log_nonpos (by linarith) h2
  rw [abs_of_nonneg hl, max_eq_left (by linarith)]
  linarith

lemma hasDerivAt_adiv (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => a / y) (-(a / y ^ 2)) y := by
  have h := (hasDerivAt_inv hy).const_mul a
  have e : (fun y : ℝ => a / y) = fun y => a * y⁻¹ := by funext y; rw [div_eq_mul_inv]
  rw [e]
  exact h.congr_deriv (by rw [div_eq_mul_inv]; ring)

noncomputable def Kx (a y : ℝ) : ℝ := Real.exp (-(a / y) ^ 2 / 2)

lemma hasDerivAt_Kx (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => Kx a y) (Kx a y * (a ^ 2 / y ^ 3)) y := by
  unfold Kx
  have hu := hasDerivAt_adiv a hy
  have h2 := ((hu.fun_pow 2).fun_neg.div_const 2).exp
  refine h2.congr_deriv ?_
  congr 1
  rw [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  field_simp

lemma hasDerivAt_logmul {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun y => Real.log (c * y)) (1 / y) y := by
  have := ((hasDerivAt_id' y).const_mul c).log (by positivity)
  convert this using 1
  field_simp

noncomputable def phiInt (a y : ℝ) : ℝ := eta2 y * (swD (a / y) * (1 / y)) / y

lemma swD_div {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    swD (a / y) = (2 * (a / y) - (a / y) ^ 3) * Kx a y := by
  unfold swD Kx
  rw [if_pos (div_pos ha hy)]

noncomputable def Phi1 (a y : ℝ) : ℝ :=
  -(1 / a) * (4 * Real.log (4 * y) * (a / y) ^ 2 * Kx a y - 4 * Kx a y)

noncomputable def Phi2 (a y : ℝ) : ℝ :=
  -(1 / a) * (-4 * Real.log y * (a / y) ^ 2 * Kx a y + 4 * Kx a y)

lemma hasDerivAt_Phi1 {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun y => Phi1 a y)
      (4 * Real.log (4 * y) * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y) y := by
  unfold Phi1
  have hK := hasDerivAt_Kx a hy.ne'
  have hL := hasDerivAt_logmul (by norm_num : (0:ℝ) < 4) hy
  have hu := hasDerivAt_adiv a hy.ne'
  have h := ((((hL.const_mul 4).fun_mul (hu.fun_pow 2)).fun_mul hK).fun_sub
    (hK.const_mul 4)).const_mul (-(1 / a))
  refine h.congr_deriv ?_
  rw [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  field_simp
  ring

lemma hasDerivAt_Phi2 {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun y => Phi2 a y)
      (-4 * Real.log y * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y) y := by
  unfold Phi2
  have hK := hasDerivAt_Kx a hy.ne'
  have hL := Real.hasDerivAt_log hy.ne'
  have hu := hasDerivAt_adiv a hy.ne'
  have h := ((((hL.const_mul (-4)).fun_mul (hu.fun_pow 2)).fun_mul hK).fun_add
    (hK.const_mul 4)).const_mul (-(1 / a))
  refine h.congr_deriv ?_
  rw [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  field_simp
  ring


/-! ### Taylor bounds for exp(-y) -/

noncomputable def E (n : ℕ) (y : ℝ) : ℝ := ∑ i ∈ Finset.range n, (-y) ^ i / (i.factorial : ℝ)

lemma hasDerivAt_E (n : ℕ) (y : ℝ) : HasDerivAt (E (n + 1)) (-E n y) y := by
  induction n generalizing y with
  | zero =>
    have h : E 1 = fun _ => 1 := by funext y; simp [E]
    rw [h]; simpa [E] using hasDerivAt_const y (1 : ℝ)
  | succ n ih =>
    have hfun : E (n + 1 + 1) = fun y => E (n + 1) y + (-y) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext y; simp only [E]; rw [Finset.sum_range_succ]
    rw [hfun]
    have h2 : HasDerivAt (fun y : ℝ => (-y) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (-((-y) ^ n / (n.factorial : ℝ))) y := by
      have := ((hasDerivAt_neg y).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    refine ((ih y).add h2).congr_deriv ?_
    simp only [E]; rw [Finset.sum_range_succ]; ring

lemma E_alt (n : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ n * (Real.exp (-y) - E n y) := by
  induction n with
  | zero => intro y _; simp [E]; positivity
  | succ n ih =>
    intro y hy
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x => (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) - E (n + 1) x))
        ((-1) ^ n * (Real.exp (-x) - E n x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      exact ((h1.sub (hasDerivAt_E n x)).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv (by ring)
    have hmono : MonotoneOn (fun x => (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) - E (n + 1) x)) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).hasDerivWithinAt)
      intro x hx
      rw [interior_Ici] at hx
      exact ih x (le_of_lt hx)
    have hE0 : E (n + 1) 0 = 1 := by
      simp only [E]; rw [Finset.sum_range_succ']; simp
    have h0 : (fun x => (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) - E (n + 1) x)) 0 = 0 := by
      simp only [neg_zero, Real.exp_zero, hE0, sub_self, mul_zero]
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    rw [h0] at this; exact this

lemma exp_le_E {n : ℕ} (hn : Odd n) {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ E n y := by
  have := E_alt n y hy
  rw [hn.neg_one_pow] at this
  linarith

lemma E_le_exp {n : ℕ} (hn : Even n) {y : ℝ} (hy : 0 ≤ y) : E n y ≤ Real.exp (-y) := by
  have := E_alt n y hy
  rw [hn.neg_one_pow] at this
  linarith

/-! ### Verified polynomial evaluation over ℚ -/

def pe (p : List ℚ) (x : ℝ) : ℝ := p.foldr (fun c acc => (c : ℝ) + x * acc) 0

lemma pe_nil (x : ℝ) : pe [] x = 0 := rfl
lemma pe_cons (c : ℚ) (p : List ℚ) (x : ℝ) : pe (c :: p) x = (c : ℝ) + x * pe p x := rfl

def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

lemma pe_padd : ∀ (p q : List ℚ) (x : ℝ), pe (padd p q) x = pe p x + pe q x
  | [], q, x => by rw [padd, pe_nil, zero_add]
  | a :: p, [], x => by rw [padd, pe_nil, add_zero]
  | a :: p, b :: q, x => by
      rw [padd, pe_cons, pe_cons, pe_cons, pe_padd p q x]; push_cast; ring

def psc (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: psc c p

lemma pe_psc (c : ℚ) : ∀ (p : List ℚ) (x : ℝ), pe (psc c p) x = c * pe p x
  | [], x => by rw [psc, pe_nil, mul_zero]
  | a :: p, x => by rw [psc, pe_cons, pe_cons, pe_psc c p x]; push_cast; ring

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psc a q) (0 :: pmul p q)

lemma pe_pmul : ∀ (p q : List ℚ) (x : ℝ), pe (pmul p q) x = pe p x * pe q x
  | [], q, x => by rw [pmul, pe_nil, zero_mul]
  | a :: p, q, x => by
      rw [pmul, pe_padd, pe_psc, pe_cons, pe_cons, pe_pmul p q x]; push_cast; ring

def pcomp : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: p, q => padd [c] (pmul q (pcomp p q))

lemma pe_pcomp : ∀ (p q : List ℚ) (x : ℝ), pe (pcomp p q) x = pe p (pe q x)
  | [], q, x => by rw [pcomp, pe_nil, pe_nil]
  | c :: p, q, x => by
      rw [pcomp, pe_padd, pe_pmul, pe_pcomp p q x, pe_cons, pe_cons, pe_nil]; ring

def negSum : List ℚ → ℚ
  | [] => 0
  | c :: p => min c 0 + negSum p

lemma negSum_nonpos : ∀ p : List ℚ, negSum p ≤ 0
  | [] => le_refl _
  | c :: p => by
      rw [negSum]
      have h1 := negSum_nonpos p
      have h2 := min_le_right c 0
      linarith

lemma pe_ge_negSum {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ∀ p : List ℚ, ((negSum p : ℚ) : ℝ) ≤ pe p τ
  | [] => by rw [negSum, pe_nil, Rat.cast_zero]
  | c :: p => by
      have ih := pe_ge_negSum h0 h1 p
      have hn : ((negSum p : ℚ) : ℝ) ≤ 0 := by exact_mod_cast negSum_nonpos p
      have hmin : ((min c 0 : ℚ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast min_le_left c 0
      rw [negSum, pe_cons, Rat.cast_add]
      nlinarith [mul_le_mul_of_nonneg_left ih h0]

lemma pe_head_tail (r : List ℚ) (τ : ℝ) : pe r τ = ((r.headD 0 : ℚ) : ℝ) + τ * pe r.tail τ := by
  cases r with
  | nil => rw [pe_nil, List.headD_nil, List.tail_nil, pe_nil, Rat.cast_zero, mul_zero, add_zero]
  | cons c cs => rfl

def checkI (p : List ℚ) (l h : ℚ) : Bool :=
  decide (0 ≤ (pcomp p [l, h]).headD 0 + negSum (pcomp p [l, h]).tail)

lemma checkI_sound {p : List ℚ} {l h : ℚ} (hc : checkI p l h = true) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : 0 ≤ pe p ((l : ℝ) + (h : ℝ) * τ) := by
  have e : pe p ((l : ℝ) + (h : ℝ) * τ) = pe (pcomp p [l, h]) τ := by
    rw [pe_pcomp, pe_cons, pe_cons, pe_nil]; congr 1; ring
  rw [e, pe_head_tail]
  have hd : (0 : ℚ) ≤ (pcomp p [l, h]).headD 0 + negSum (pcomp p [l, h]).tail :=
    of_decide_eq_true hc
  have hdR : (0 : ℝ) ≤ (((pcomp p [l, h]).headD 0 : ℚ) : ℝ) + ((negSum (pcomp p [l, h]).tail : ℚ) : ℝ) := by
    exact_mod_cast hd
  have hn : ((negSum (pcomp p [l, h]).tail : ℚ) : ℝ) ≤ 0 := by exact_mod_cast negSum_nonpos _
  have hge := pe_ge_negSum h0 h1 (pcomp p [l, h]).tail
  nlinarith [mul_le_mul_of_nonneg_left hge h0]

lemma step_sound {p : List ℚ} {a b : ℚ} (hab : a < b) (hI : checkI p a (b - a) = true) {x : ℝ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) : 0 ≤ pe p x := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have h0 : 0 ≤ (x - a) / ((b : ℝ) - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (x - a) / ((b : ℝ) - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hne : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr habR.ne'
  have hx : x = (a : ℝ) + ((b - a : ℚ) : ℝ) * ((x - a) / ((b : ℝ) - a)) := by
    rw [Rat.cast_sub, mul_div_cancel₀ _ hne]; ring
  rw [hx]
  exact checkI_sound hI h0 h1

def checkChain (p : List ℚ) : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && checkI p a (b - a) && checkChain p (b :: rest)
  | _ => true

def lastOr : ℚ → List ℚ → ℚ
  | a, [] => a
  | _, b :: rest => lastOr b rest

lemma checkChain_sound (p : List ℚ) : ∀ (rest : List ℚ) (a b : ℚ),
    checkChain p (a :: b :: rest) = true →
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (lastOr b rest : ℝ) → 0 ≤ pe p x := by
  intro rest
  induction rest with
  | nil =>
    intro a b hc x hax hxb
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact step_sound hc.1.1 hc.1.2 hax hxb
  | cons c rest ih =>
    intro a b hc x hax hxb
    have h' : ((decide (a < b) && checkI p a (b - a)) && checkChain p (b :: c :: rest)) = true := hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨hab, hI⟩, hrest⟩ := h'
    have hab' : a < b := of_decide_eq_true hab
    rcases le_or_gt x b with hxb' | hxb'
    · exact step_sound hab' hI hax hxb'
    · exact ih b c hrest x hxb'.le hxb

def Ecoef : ℕ → List ℚ
  | 0 => []
  | n + 1 => Ecoef n ++ [(-1) ^ n / (n.factorial : ℚ)]

lemma pe_append_single : ∀ (p : List ℚ) (c : ℚ) (x : ℝ),
    pe (p ++ [c]) x = pe p x + c * x ^ p.length
  | [], c, x => by simp [pe_cons, pe_nil]
  | a :: p, c, x => by
      rw [List.cons_append, pe_cons, pe_cons, pe_append_single p c x, List.length_cons, pow_succ]
      ring

lemma Ecoef_length : ∀ n : ℕ, (Ecoef n).length = n
  | 0 => rfl
  | n + 1 => by rw [Ecoef, List.length_append, Ecoef_length n]; rfl

lemma pe_Ecoef : ∀ (n : ℕ) (y : ℝ), pe (Ecoef n) y = E n y
  | 0, y => by simp [Ecoef, E, pe_nil]
  | n + 1, y => by
      rw [Ecoef, pe_append_single, Ecoef_length, pe_Ecoef n y, E, E, Finset.sum_range_succ]
      push_cast
      rw [neg_pow]
      ring

lemma pe_lin (c : ℚ) (a : ℝ) : pe [0, c] a = (c : ℝ) * a := by
  rw [pe_cons, pe_cons, pe_nil]; push_cast; ring

lemma pe_quad (c : ℚ) (a : ℝ) : pe [0, 0, c] a = (c : ℝ) * a ^ 2 := by
  rw [pe_cons, pe_cons, pe_cons, pe_nil]; push_cast; ring

/-! ### The two certificates -/

noncomputable def T3 (a : ℝ) : ℝ := 1 + 8 * a ^ 2 + (8 * a ^ 2) ^ 2 / 2 + (8 * a ^ 2) ^ 3 / 6

def t3l : List ℚ := [1, 0, 8, 0, 32, 0, 256 / 3]

lemma pe_t3l (a : ℝ) : pe t3l a = T3 a := by
  simp only [t3l, pe_cons, pe_nil]; unfold T3; push_cast; ring

def qU : List ℚ :=
  padd (pmul [0, 200 / 49] (pcomp (Ecoef 6) [0, 46 / 49]))
    (psc (-4) (padd (psc 2 (pcomp (Ecoef 9) [0, 0, 2]))
      (padd (psc (-1) (pcomp (Ecoef 8) [0, 0, 1 / 2])) (psc (-1) (pcomp (Ecoef 14) [0, 0, 8])))))

def qL : List ℚ :=
  padd (pmul (pmul [0, 200 / 49] (pcomp (Ecoef 10) [0, 46 / 49])) t3l)
    (psc (-1) (padd (pmul (psc 4 (padd (pcomp (Ecoef 11) [0, 0, 1 / 2])
      (psc (-2) (pcomp (Ecoef 18) [0, 0, 2])))) t3l) [4]))

lemma pe_qU (a : ℝ) : pe qU a = 200 / 49 * a * E 6 (46 / 49 * a) -
    4 * (2 * E 9 (2 * a ^ 2) - E 8 (a ^ 2 / 2) - E 14 (8 * a ^ 2)) := by
  simp only [qU, pe_padd, pe_pmul, pe_psc, pe_pcomp, pe_Ecoef, pe_lin, pe_quad]
  push_cast
  ring_nf

lemma pe_qL (a : ℝ) : pe qL a = 200 / 49 * a * E 10 (46 / 49 * a) * T3 a -
    (4 * (E 11 (a ^ 2 / 2) - 2 * E 18 (2 * a ^ 2)) * T3 a + 4) := by
  simp only [qL, pe_padd, pe_pmul, pe_psc, pe_pcomp, pe_Ecoef, pe_lin, pe_quad, pe_t3l, pe_cons, pe_nil]
  push_cast
  ring_nf

lemma qU_head : qU.headD 0 = 0 := by decide +kernel
lemma qL_head : qL.headD 0 = 0 := by decide +kernel

lemma qU_chain : checkChain qU.tail
    [0, 1/10, 1/5, 1/4, 11/40, 3/10, 13/40, 3/8, 19/40, 23/40, 27/40, 7/10] = true := by
  decide +kernel

lemma qL_chain : checkChain qL.tail
    [0, 1/10, 1/5, 3/10, 2/5, 1/2, 3/5, 7/10, 4/5, 9/10, 1, 11/10, 6/5, 13/10, 7/5, 3/2] = true := by
  decide +kernel

lemma QU_pos (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 7 / 10) :
    0 ≤ 200 / 49 * a * E 6 (46 / 49 * a) -
      4 * (2 * E 9 (2 * a ^ 2) - E 8 (a ^ 2 / 2) - E 14 (8 * a ^ 2)) := by
  rw [← pe_qU, pe_head_tail, qU_head, Rat.cast_zero, zero_add]
  have := checkChain_sound qU.tail _ 0 (1/10) qU_chain a (by simpa using h0)
    (by norm_num [lastOr]; linarith)
  positivity

lemma QL_pos (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 3 / 2) :
    0 ≤ 200 / 49 * a * E 10 (46 / 49 * a) * T3 a -
      (4 * (E 11 (a ^ 2 / 2) - 2 * E 18 (2 * a ^ 2)) * T3 a + 4) := by
  rw [← pe_qL, pe_head_tail, qL_head, Rat.cast_zero, zero_add]
  have := checkChain_sound qL.tail _ 0 (1/10) qL_chain a (by simpa using h0)
    (by norm_num [lastOr]; linarith)
  positivity

/-! ### The scalar inequality -/

lemma U_bound (a : ℝ) (ha : 0 < a) :
    4 * (2 * Real.exp (-(2 * a ^ 2)) - Real.exp (-(a ^ 2 / 2)) - Real.exp (-(8 * a ^ 2))) ≤
      200 / 49 * a * Real.exp (-(46 / 49 * a)) := by
  rcases le_or_gt a (7 / 10) with h7 | h7
  · have b1 := exp_le_E (n := 9) (by decide) (y := 2 * a ^ 2) (by positivity)
    have b2 := E_le_exp (n := 8) (by decide) (y := a ^ 2 / 2) (by positivity)
    have b3 := E_le_exp (n := 14) (by decide) (y := 8 * a ^ 2) (by positivity)
    have b4 := E_le_exp (n := 6) (by decide) (y := 46 / 49 * a) (by positivity)
    have hq := QU_pos a ha.le h7
    have c4 := mul_le_mul_of_nonneg_left b4 (by positivity : (0:ℝ) ≤ 200 / 49 * a)
    nlinarith
  · have hsplit : Real.exp (-(2 * a ^ 2)) = Real.exp (-(a ^ 2 / 2)) * Real.exp (-(3 / 2 * a ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hhalf : Real.exp (-(3 / 2 * a ^ 2)) ≤ 1 / 2 := by
      have hx : (0.735 : ℝ) ≤ 3 / 2 * a ^ 2 := by nlinarith
      have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 3 / 2 * a ^ 2)
      have h2 : 2 ≤ Real.exp (3 / 2 * a ^ 2) := by nlinarith [sq_nonneg (3 / 2 * a ^ 2 - 0.735)]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    have hp := Real.exp_pos (-(a ^ 2 / 2))
    have h8 := Real.exp_pos (-(8 * a ^ 2))
    have hR : 0 ≤ 200 / 49 * a * Real.exp (-(46 / 49 * a)) := by positivity
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hhalf hp.le]

lemma L_bound (a : ℝ) (ha : 0 < a) :
    -(4 * (2 * Real.exp (-(2 * a ^ 2)) - Real.exp (-(a ^ 2 / 2)) - Real.exp (-(8 * a ^ 2)))) ≤
      200 / 49 * a * Real.exp (-(46 / 49 * a)) := by
  rcases le_or_gt a (3 / 2) with h15 | h15
  · have b1 := exp_le_E (n := 11) (by decide) (y := a ^ 2 / 2) (by positivity)
    have b2 := E_le_exp (n := 18) (by decide) (y := 2 * a ^ 2) (by positivity)
    have b4 := E_le_exp (n := 10) (by decide) (y := 46 / 49 * a) (by positivity)
    have hT := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 8 * a ^ 2) 4
    have hT' : ∑ i ∈ Finset.range 4, (8 * a ^ 2) ^ i / (i.factorial : ℝ) = T3 a := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      unfold T3; ring
    rw [hT'] at hT
    have hTpos : 0 < T3 a := by unfold T3; positivity
    have b3 : Real.exp (-(8 * a ^ 2)) * T3 a ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    have hq := QL_pos a ha.le h15
    have c1 := mul_le_mul_of_nonneg_right b1 hTpos.le
    have c2 := mul_le_mul_of_nonneg_right b2 hTpos.le
    have c4 := mul_le_mul_of_nonneg_right b4 (by positivity : (0:ℝ) ≤ 200 / 49 * a * T3 a)
    have key : (-(4 * (2 * Real.exp (-(2 * a ^ 2)) - Real.exp (-(a ^ 2 / 2)) -
        Real.exp (-(8 * a ^ 2)))) - 200 / 49 * a * Real.exp (-(46 / 49 * a))) * T3 a ≤ 0 := by
      nlinarith
    by_contra hc
    push_neg at hc
    have := mul_pos (sub_pos.2 hc) hTpos
    linarith
  · have hc : -(a ^ 2 / 2) + 46 / 49 * a ≤ -9 / 8 + 69 / 49 := by nlinarith
    have hE1 : Real.exp (-(a ^ 2 / 2) + 46 / 49 * a) ≤ 50 / 49 * a := by
      calc Real.exp (-(a ^ 2 / 2) + 46 / 49 * a) ≤ Real.exp (-9 / 8 + 69 / 49) := Real.exp_le_exp.mpr hc
        _ ≤ 1 / (1 - (-9 / 8 + 69 / 49)) :=
            Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        _ ≤ 50 / 49 * a := by rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hsplit : Real.exp (-(a ^ 2 / 2)) =
        Real.exp (-(a ^ 2 / 2) + 46 / 49 * a) * Real.exp (-(46 / 49 * a)) := by
      rw [← Real.exp_add]; ring_nf
    have e82 : Real.exp (-(8 * a ^ 2)) ≤ Real.exp (-(2 * a ^ 2)) := Real.exp_le_exp.mpr (by nlinarith)
    have hpos := Real.exp_pos (-(46 / 49 * a))
    have hpos2 := Real.exp_pos (-(2 * a ^ 2))
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_right hE1 hpos.le]

/-! ### Closed form of the derivative -/

lemma Iw_pos {a : ℝ} (ha : 0 < a) :
    Iw a = 4 / a * (2 * Real.exp (-(2 * a ^ 2)) - Real.exp (-(a ^ 2 / 2)) - Real.exp (-(8 * a ^ 2))) := by
  show ∫ y in Ioi (0:ℝ), phiInt a y = _
  have hres : ∫ y in Ioi (0:ℝ), phiInt a y = ∫ y in Ioc (1 / 4 : ℝ) 1, phiInt a y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro y hy; simp only [mem_Ioc] at hy; simp only [mem_Ioi]; linarith [hy.1]
    · intro y hy
      simp only [mem_diff, mem_Ioi, mem_Ioc, not_and_or, not_lt, not_le] at hy
      have h0 : eta2 y = 0 := by
        rcases hy.2 with h | h
        · rcases eq_or_lt_of_le h with h' | h'
          · rw [h', eta2_low (le_refl _) (by norm_num)]; norm_num
          · exact sw_eta2_zero (by simp only [mem_Icc, not_and_or, not_le]; left; exact h')
        · exact sw_eta2_zero (by simp only [mem_Icc, not_and_or, not_le]; right; exact h)
      simp only [phiInt, h0, zero_mul, zero_div]
  rw [hres, ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  have hφ1 : EqOn (phiInt a)
      (fun y => 4 * Real.log (4 * y) * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y)
      (uIcc (1 / 4) (1 / 2)) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    obtain ⟨h1, h2⟩ := hy
    simp only [phiInt]
    rw [eta2_low h1 h2, swD_div ha (by linarith)]
  have hφ2 : EqOn (phiInt a)
      (fun y => -4 * Real.log y * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y)
      (uIcc (1 / 2) 1) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    obtain ⟨h1, h2⟩ := hy
    simp only [phiInt]
    rw [eta2_high h1 h2, swD_div ha (by linarith)]
  have hc1 : ContinuousOn
      (fun y => 4 * Real.log (4 * y) * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y)
      (uIcc (1 / 4) (1 / 2)) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    apply ContinuousAt.continuousWithinAt
    unfold Kx
    fun_prop (disch := positivity)
  have hc2 : ContinuousOn
      (fun y => -4 * Real.log y * ((2 * (a / y) - (a / y) ^ 3) * Kx a y * (1 / y)) / y)
      (uIcc (1 / 2) 1) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    apply ContinuousAt.continuousWithinAt
    unfold Kx
    fun_prop (disch := positivity)
  have hint1 : IntervalIntegrable (phiInt a) MeasureTheory.volume (1 / 4) (1 / 2) :=
    (hc1.congr hφ1).intervalIntegrable
  have hint2 : IntervalIntegrable (phiInt a) MeasureTheory.volume (1 / 2) 1 :=
    (hc2.congr hφ2).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr hφ1, intervalIntegral.integral_congr hφ2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Phi1 a y)
      (fun y hy => hasDerivAt_Phi1 ha (by rw [uIcc_of_le (by norm_num)] at hy; linarith [hy.1]))
      hc1.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Phi2 a y)
      (fun y hy => hasDerivAt_Phi2 ha (by rw [uIcc_of_le (by norm_num)] at hy; linarith [hy.1]))
      hc2.intervalIntegrable]
  have k1 : Kx a (1 / 2) = Real.exp (-(2 * a ^ 2)) := by unfold Kx; congr 1; field_simp
  have k2 : Kx a (1 / 4) = Real.exp (-(8 * a ^ 2)) := by unfold Kx; congr 1; field_simp; ring
  have k3 : Kx a 1 = Real.exp (-(a ^ 2 / 2)) := by unfold Kx; congr 1; field_simp
  have l1 : Real.log (4 * (1 / 2)) = Real.log 2 := by norm_num
  have l2 : Real.log (4 * (1 / 4)) = 0 := by norm_num
  have l3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  simp only [Phi1, Phi2]
  rw [k1, k2, k3, l1, l2, l3, Real.log_one]
  field_simp
  ring

lemma deriv_sw (s : ℝ) : deriv starWeight s = 49 * Iw (49 * s) := by
  have h := (sw_mconv_hasDerivAt (49 * s)).comp s ((hasDerivAt_id' s).const_mul 49)
  have e : starWeight = (mconv eta2 etaT2) ∘ (fun t => 49 * t) := by funext t; rfl
  rw [e, h.deriv]; unfold Iw; ring

theorem starWeight_deriv_envelope :
    ∀ s : ℝ, |deriv starWeight s| ≤ 200 * Real.exp (-46 * |s|) := by
  intro s
  rw [deriv_sw]
  rcases le_or_gt s 0 with hs | hs
  · rw [Iw_nonpos (by linarith), mul_zero, abs_zero]; positivity
  · have ha : 0 < 49 * s := by positivity
    rw [Iw_pos ha, abs_of_pos hs]
    have hU := U_bound (49 * s) ha
    have hL := L_bound (49 * s) ha
    have e1 : 200 / 49 * (49 * s) * Real.exp (-(46 / 49 * (49 * s))) = 200 * s * Real.exp (-46 * s) := by
      rw [show -(46 / 49 * (49 * s)) = -46 * s by ring]; ring
    rw [e1] at hU hL
    have e2 : 49 * (4 / (49 * s) * (2 * Real.exp (-(2 * (49 * s) ^ 2)) - Real.exp (-((49 * s) ^ 2 / 2)) -
        Real.exp (-(8 * (49 * s) ^ 2)))) = (4 * (2 * Real.exp (-(2 * (49 * s) ^ 2)) -
        Real.exp (-((49 * s) ^ 2 / 2)) - Real.exp (-(8 * (49 * s) ^ 2)))) / s := by
      field_simp
    rw [e2, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    constructor <;> nlinarith

end Sol_LL_Task580_env

open LL_Task580 in
theorem solution :
    ∀ s : ℝ, |deriv starWeight s| ≤ 200 * Real.exp (-46 * |s|) := Sol_LL_Task580_env.starWeight_deriv_envelope
