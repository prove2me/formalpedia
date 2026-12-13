-- Prove2me | solution 1 for SqueezeSense.lemma_33
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:22:50.457055+00:00
-- url     : https://prove2.me/submissions/35a948b3-c875-4135-a182-5bacd3f4c66e

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L32 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 2 volume) ≤
      ENNReal.ofReal (Real.sqrt (5 / Real.pi) * z / (2 : ℝ) ^ ((t : ℝ) / 2))

def L33 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2))

end SqueezeSense

-- NormGauss
section
open MeasureTheory

namespace SqueezeSense

theorem gauss_total (μ : E2) (v : ℝ) (hv : 0 < v) :
    intE2 (fun y => ENNReal.ofReal (g2 μ v y)) = 1 := by
  let b := (2 * v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hn : ∫ y, g2 μ v y = 1 := by
    have h (y : E2) : -(‖y - μ‖ ^ 2) / (2 * v) = -b * ‖y - μ‖ ^ 2 := by
      unfold b
      ring
    simp only [g2, h]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : E2 => Real.exp (-b * ‖y‖ ^ 2)) μ,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    norm_num [E2, finrank_euclideanSpace, b]
    field_simp
  have hi : Integrable (g2 μ v) volume := by
    by_contra h
    have h0 := integral_undef h
    rw [hn] at h0
    exact one_ne_zero h0
  have hp : 0 ≤ᵐ[volume] (g2 μ v) := by
    refine ae_of_all _ fun y => ?_
    change 0 ≤ g2 μ v y
    unfold g2
    positivity
  rw [intE2, ← ofReal_integral_eq_lintegral_ofReal hi hp, hn, ENNReal.ofReal_one]

theorem coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1 := by
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  let C := WithLp.ofLp (p := 2) ⁻¹' S
  have hc : MeasurableSet C := hs.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have h (y : E2) : ENNReal.ofReal (coinDens y) = C.indicator (fun _ => (1 : ENNReal)) y := by
    have he : y ∈ C ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := by
      change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1) ↔ _
      simp only [Fin.forall_fin_two]
      tauto
    simp [Set.indicator, he, coinDens, apply_ite ENNReal.ofReal]
  simp only [intE2, h]
  rw [lintegral_indicator hc, setLIntegral_one]
  rw [show volume C = volume S from
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

end SqueezeSense
end

-- ParityTail
section
open MeasureTheory

namespace SqueezeSense
namespace ParityTail

private def box (t : ℕ) : Set E2 :=
  WithLp.ofLp (p := 2) ⁻¹' Set.Icc (fun _ : Fin 2 => -2*(t:ℝ)) (fun _ => 2*(t:ℝ))

private theorem box_meas (t : ℕ) : MeasurableSet (box t) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private theorem box_vol (t : ℕ) :
    volume (box t) = (ENNReal.ofReal (4*t))^2 := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 2*(t:ℝ) - -2*t = 4*t by ring]

private theorem inner_le (t : ℕ) (f : E2 → ℝ) (hf : Continuous f) :
    (∫⁻ y in box t, ‖f y‖ₑ) ≤ eLpNorm f 2 volume * ENNReal.ofReal (4*t) := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    hf.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ, box_vol, ← ENNReal.rpow_natCast_mul]
  norm_num
  exact mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _

private theorem far {t : ℕ} {μ y : E2} (hx : ∀ i : Fin 2, |μ i| ≤ t) (hy : y ∉ box t) :
    (t:ℝ) ≤ ‖y - μ‖ := by
  by_contra! h
  apply hy
  have hb (i : Fin 2) : |y i| ≤ 2 * t := by
    have hu : |y i - μ i| ≤ ‖y-μ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-μ) i
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hu.trans h.le)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hx i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun i => by simpa [neg_mul] using (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem coord_le {t : ℕ} (a : Fin t → ℝ) (x : Fin t → Bool)
    (ha : ∀ i, a i ^ 2 ≤ 1) : |∑ j, a j * bit (x j)| ≤ t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans (by simp)
  intro i _
  cases h : x i
  · simp [bit]
  · simp only [bit, if_true, mul_one]
    exact abs_le.mpr ⟨by nlinarith [ha i],by nlinarith [ha i]⟩

private theorem compare_gauss {t : ℕ} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2)
    {μ y : E2} (hy : (t:ℝ) ≤ ‖y - μ‖) :
    g2 μ v y ≤ 2 * Real.exp (-(t:ℝ)^2/2) * g2 μ (2*v) y := by
  have hsq : (t:ℝ)^2 ≤ ‖y-μ‖^2 := by gcongr
  have h : -‖y-μ‖^2 / (2*v) ≤ -(t:ℝ)^2/2 + -‖y-μ‖^2 / (2*(2*v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg (t:ℝ))]
  unfold g2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (show 0 ≤ (2 * Real.pi * v)⁻¹ by positivity)).trans ?_
  rw [Real.exp_add]
  exact le_of_eq (by field_simp)

private theorem outer_le (z : ℝ) (hz : 1 ≤ z) {t : ℕ} (a b : Fin t → ℝ)
    (hab : ∀ i, a i ^ 2 + b i ^ 2 ≤ 1) (σ : Fin t → Bool) :
    (∫⁻ y in (box t)ᶜ, ‖walsh (pParity (vz z) a b) σ y‖ₑ) ≤
      ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
  let w := 2 * Real.exp (-(t:ℝ)^2/2)
  let μ (x : Fin t → Bool) := vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j))
  let g (x : Fin t → Bool) (y : E2) := g2 (μ x) (2 * vz z) y
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : 0 < vz z := by
    have h : 0 < z := by linarith
    unfold vz
    positivity
  have hv' : vz z ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : 2 ≤ 10*z^2)
  have hm (x : Fin t → Bool) (i : Fin 2) : |μ x i| ≤ t := by
    fin_cases i
    · exact coord_le a x fun j => by nlinarith [hab j, sq_nonneg (b j)]
    · exact coord_le b x fun j => by nlinarith [hab j, sq_nonneg (a j)]
  have hg (x : Fin t → Bool) (y : E2) : 0 ≤ g x y := by unfold g g2; positivity
  have hgm (x : Fin t → Bool) : Measurable (fun y => ENNReal.ofReal (g x y)) := by
    have hcg : Continuous (g x) := by unfold g g2; fun_prop
    exact hcg.measurable.ennreal_ofReal
  have hgn (x : Fin t → Bool) :
      (∫⁻ y, ENNReal.ofReal (g x y)) = 1 :=
    gauss_total (μ x) _ (by positivity)
  let major := fun y => ENNReal.ofReal (w / 2^t) *
    ∑ x, ENNReal.ofReal (g x y)
  have hmaj : (∫⁻ y, major y) = ENNReal.ofReal w := by
    unfold major
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ (fun x _ => hgm x)]
    simp_rw [hgn]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => zero_le_one),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (2:ℝ)^t ≠ 0)]
  change _ ≤ ENNReal.ofReal w
  rw [← hmaj]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := (box t)ᶜ)) (le_refl major))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (box_meas t).compl] with y hy
  unfold major
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x y),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [walsh, avgAll, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^t),
    div_mul_eq_mul_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (by positivity)
  intro x _
  have hsign : |walshSign x σ| = 1 := by unfold walshSign; split <;> norm_num
  rw [abs_mul, hsign, one_mul, abs_of_nonneg (show 0 ≤ pParity (vz z) a b x y by
    unfold pParity g2; positivity)]
  exact compare_gauss hv hv' (far (hm x) hy)

end ParityTail
end SqueezeSense

namespace SqueezeSense
open ParityTail

private theorem avgLinear {t : ℕ} (ht : 2 ≤ t) {f g : (Fin t → Bool) → ENNReal}
    (c d : ENNReal) (h : ∀ s, f s ≤ g s * c + d) :
    avgNonzero f ≤ avgNonzero g * c + d := by
  have hc : ((nonzeroStrs t).card : ENNReal) = 2^t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ENNReal.natCast_sub]
  have hn : (2:ENNReal)^t - 1 ≠ 0 :=
    (tsub_pos_iff_lt.mpr (one_lt_pow₀ (by norm_num) (by omega))).ne'
  have hfin : (2:ENNReal)^t - 1 ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) tsub_le_self
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum (fun s _ => h s)) _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hc,
    ENNReal.add_div, mul_comm _ d, ENNReal.mul_div_cancel_right hn hfin,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- Compare the Walsh L¹ and L² norms inside the square of side 4t.
Outside, each Gaussian density is dominated by its doubled-variance
counterpart times the tail factor. -/
theorem parity_tail (h32 : L32) : L33 := by
  intro z hz t ht a b hab
  have hz' : 0 < z := by linarith
  let f := fun s => walsh (pParity (vz z) a b) s
  have hcont (s) : Continuous (f s) := by
    unfold f walsh avgAll pParity g2
    fun_prop
  have hcmp (s : Fin t → Bool) : eLpNorm (f s) 1 volume ≤
      eLpNorm (f s) 2 volume * ENNReal.ofReal (4*t) + ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_add_compl _ (box_meas t)]
    exact add_le_add (inner_le t _ (hcont s)) (outer_le z hz a b hab s)
  refine (avgLinear ht _ _ hcmp).trans ?_
  refine (add_le_add (mul_le_mul_left (h32 z hz t ht a b hab) _) le_rfl).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Real.sqrt_div (by norm_num)]
  exact le_of_eq (by congr 2; ring)
end SqueezeSense
end

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- WalshEnergy
section
open MeasureTheory

namespace SqueezeSense
namespace WalshEnergy

private lemma orthog {t : ℕ} (x y : Fin t → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^t else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin t → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma parseval {t : ℕ} (p : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    ∑ s, (walsh p s y)^2 = (∑ x, (p x y)^2) / (2:ℝ)^t := by
  have oneTerm (s : Fin t → Bool) :
      (walsh p s y)^2 = (∑ x, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) / ((2:ℝ)^t)^2 := by
    unfold walsh avgAll
    rw [div_pow, sq (∑ _, _), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
  simp_rw [oneTerm]
  rw [← Finset.sum_div, Finset.sum_comm]
  have inner (x : Fin t → Bool) :
      (∑ s, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) = (2:ℝ)^t * (p x y)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthog, ite_mul, zero_mul]
    simp [sq]
  simp_rw [inner]
  rw [← Finset.mul_sum]
  field_simp

private lemma gaussian_sq (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫⁻ y, ENNReal.ofReal (g2 μ v y ^ 2)) = ENNReal.ofReal (1/(4 * Real.pi * v)) := by
  have he (y : E2) : g2 μ v y ^ 2 = 1 / (4 * Real.pi * v) * g2 μ (v/2) y := by
    unfold g2
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show 2 * (-‖y - μ‖ ^ 2 / (2 * v)) = -‖y - μ‖ ^ 2 / (2 * (v/2)) by ring]
    field_simp
    ring
  have hm := gauss_total μ (v/2) (by positivity)
  unfold intE2 at hm
  simp_rw [he, ENNReal.ofReal_mul (show 0 ≤ 1 / (4 * Real.pi * v) by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, mul_one]

private lemma norm_sq (f : E2 → ℝ) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]

private lemma energy (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (a b : Fin t → ℝ) :
    (∑ s, eLpNorm (walsh (pParity (vz z) a b) s) 2 volume ^ 2) =
      ENNReal.ofReal (5 * z ^ 2 / (2 * Real.pi)) := by
  let p := pParity (vz z) a b
  have hz0 : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have cp (x) : Continuous (p x) := by unfold p pParity g2; fun_prop
  have cw (s) : Continuous (walsh p s) := by
    unfold walsh avgAll
    fun_prop
  have hs (x) : (∫⁻ y, ENNReal.ofReal (p x y ^ 2)) = ENNReal.ofReal (1/(4*Real.pi*vz z)) :=
    gaussian_sq _ _ hv
  change (∑ s, eLpNorm (walsh p s) 2 volume ^ 2) = _
  simp_rw [norm_sq]
  rw [← lintegral_finsetSum _ (fun s _ => show Measurable (fun y => ENNReal.ofReal (walsh p s y ^ 2)) from ((cw s).pow 2).measurable.ennreal_ofReal)]
  have he (y) : (∑ s, ENNReal.ofReal (walsh p s y ^ 2)) =
      ENNReal.ofReal (((2:ℝ)^t)⁻¹) * ∑ x, ENNReal.ofReal (p x y ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), parseval, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => show Measurable (fun y => ENNReal.ofReal (p x y ^ 2)) from ((cp x).pow 2).measurable.ennreal_ofReal)]
  simp_rw [hs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold vz
  field_simp
  ring

private lemma mean_sq {t : ℕ} (ht : 2 ≤ t) (f : (Fin t → Bool) → ENNReal) (M : ℝ)
    (hm : 0 ≤ M) (h : (∑ s, (f s)^2) ≤ ENNReal.ofReal M) :
    avgNonzero f ≤ ENNReal.ofReal (Real.sqrt (2*M / (2:ℝ)^t)) := by
  have hf (s : Fin t → Bool) : f s ≠ ⊤ := by
    have hh := lt_of_le_of_lt ((Finset.single_le_sum (f := fun s => (f s)^2)
      (fun _ _ => bot_le) (Finset.mem_univ s)).trans h) ENNReal.ofReal_lt_top
    intro hs
    simp [hs] at hh
  let g := fun s => (f s).toReal
  let S := nonzeroStrs t
  have card : S.card = 2^t - 1 := by
    simp [S, nonzeroStrs, Finset.filter_ne']
  have htwo : 2 ≤ (2:ℝ)^t :=
    le_trans (by norm_num : (2:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) ht)
  have hc : (S.card : ℝ) = 2^t - 1 := by
    rw [card, Nat.cast_sub (one_le_pow₀ (by norm_num))]
    simp
  have hg : (∑ s ∈ S, g s ^ 2) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hm).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [g, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf _)]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)) h
  have hpos : 0 < (S.card : ℝ) := by linarith
  have hg' : (∑ s ∈ S, g s) / S.card ≤ Real.sqrt (2*M / (2:ℝ)^t) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have cs : (∑ s ∈ S, g s)^2 ≤ S.card * (∑ s ∈ S, g s^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
    calc
      _ ≤ (S.card : ℝ) * M * (2:ℝ)^t := by
        exact mul_le_mul_of_nonneg_right (cs.trans (by gcongr)) (by positivity)
      _ ≤ 2*M*S.card^2 := by
        have := mul_nonneg (mul_nonneg hpos.le hm) (show 0 ≤ 2*(S.card:ℝ) - 2^t by linarith)
        nlinarith only [this]
  have hfinal := ENNReal.ofReal_le_ofReal hg'
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    hc, ENNReal.ofReal_sub _ (show (0:ℝ) ≤ 1 by norm_num), ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num)] at hfinal
  simpa [avgNonzero, S, g, ENNReal.ofReal_toReal (hf _)] using hfinal

end WalshEnergy

theorem parity_l2 : L32 := by
  intro z hz t ht a b _
  have h := WalshEnergy.mean_sq ht _ _ (by positivity) (WalshEnergy.energy z hz t a b).le
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show 2 * (5 * z ^ 2 / (2 * Real.pi)) / (2:ℝ)^t =
    5 / Real.pi * z ^ 2 / (2:ℝ)^t by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num)]
  ring_nf
end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2)) := by
  exact (parity_tail (parity_l2)) z hz t ht a b hab
