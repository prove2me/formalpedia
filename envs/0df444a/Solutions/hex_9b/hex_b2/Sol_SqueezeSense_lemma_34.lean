-- Prove2me | solution 1 for SqueezeSense.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:23:40.726675+00:00
-- url     : https://prove2.me/submissions/8f1b3811-b253-4c5b-b1d0-9d1e893f20d1

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L34 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2)))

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

-- PairGauss
section
namespace SqueezeSense
open MeasureTheory

private lemma gauss_prod_center (z : ℝ) (u v y : E2) :
    g2 u (vz z) y * g2 v (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * ‖u-v‖^2) *
        (g2 ((1/2:ℝ) • (u+v)) (vz z) y)^2 := by
  have he (x : E2) : -(‖y - x‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ‖y-x‖^2 := by
    rw [vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma abs_pair_real {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 2*δ*R^2 ≤ P*Q) :
    |P-Q|/2 + 2*δ*R ≤ ((1+δ)/2)*(P+Q) := by
  have h₁ : 4*δ*R ≤ δ*P+2*Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-2*Q)]
  have h₂ : 4*δ*R ≤ δ*Q+2*P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-2*P)]
  rcases le_total P Q with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [mul_nonneg hδ hP]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [mul_nonneg hδ hQ]

private lemma gauss_int (μ : E2) (z : ℝ) (hz : 1 ≤ z) :
    Integrable (g2 μ (vz z)) volume ∧ (∫ y, g2 μ (vz z) y) = 1 := by
  have hn : ∀ y, 0 ≤ g2 μ (vz z) y := fun y => by unfold g2 vz; positivity
  have hz0 : 0 < z := by linarith
  have h := gauss_total μ (vz z) (by unfold vz; positivity)
  have hi : Integrable (g2 μ (vz z)) volume := by
    refine ⟨(show Continuous (g2 μ (vz z)) from by unfold g2; fun_prop).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hn _)]
    exact lt_of_eq_of_lt h ENNReal.one_lt_top
  exact ⟨hi, ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hn)).trans h)⟩

/-- Gaussian overlap via a pointwise majorant involving the midpoint density. -/
theorem gauss_pair_l1 (z : ℝ) (hz : 1 ≤ z) (u v : E2) (D : ℝ) (h : ‖u - v‖ ^ 2 ≤ D) :
    (∫⁻ y, ENNReal.ofReal (|g2 u (vz z) y - g2 v (vz z) y| / 2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * D) / 2) := by
  let δ := Real.exp (-(5 / 2) * z^2 * D) / 2
  let m := (1/2:ℝ) • (u+v)
  let P := g2 u (vz z)
  let Q := g2 v (vz z)
  let R := g2 m (vz z)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ha (y : E2) : |P y-Q y|/2 + 2*δ*R y ≤ ((1+δ)/2)*(P y+Q y) := by
    refine abs_pair_real (by unfold P g2 vz; positivity) (by unfold Q g2 vz; positivity)
      (by unfold R g2 vz; positivity) hδ ?_
    dsimp only [P,Q,R,m,δ]
    rw [gauss_prod_center, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])
  obtain ⟨hP,hu⟩ := gauss_int u z hz
  obtain ⟨hQ,hv⟩ := gauss_int v z hz
  obtain ⟨hR,hm⟩ := gauss_int m z hz
  have hd : Integrable (fun y => |P y - Q y|/2) volume := (hP.sub hQ).abs.div_const _
  have hg := integral_mono (hd.add (hR.const_mul (2*δ)))
    ((hP.add hQ).const_mul ((1+δ)/2)) ha
  simp only [Pi.add_apply] at hg
  rw [integral_add hd (hR.const_mul _), integral_const_mul, hm, integral_const_mul,
    integral_add hP hQ, hu,hv] at hg
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ (fun y => by
    change 0 ≤ |P y-Q y|/2
    positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, |P y-Q y|/2) ≤ 1-δ
  linarith only [hg]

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

-- CoeffPair
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {t : ℕ}

def flip (i : Fin t) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun x := fun j => if j = i then !(x j) else x j
  invFun x := fun j => if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flip_eq (i : Fin t) (x : Fin t → Bool) : flip i x i = !(x i) := by simp [flip]
lemma flip_ne {i j : Fin t} (x : Fin t → Bool) (h : j ≠ i) : flip i x j = x j := by simp [flip,h]

lemma sign_flip (s : Fin t → Bool) (i : Fin t) (hi : s i = true) (x : Fin t → Bool) :
    walshSign (flip i x) s = -walshSign x s := by
  simp only [walshSign_product]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _
    (fun j => if s j then sgn (x j) else 1) (Finset.mem_univ i)]
  have he := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i)
    (f := fun j => if s j then sgn (flip i x j) else 1)
    (g := fun j => if s j then sgn (x j) else 1) rfl
    (fun j hj => by rw [flip_ne x (Finset.mem_erase.mp hj).1])
  rw [he, flip_eq]
  cases hx : x i <;> simp [hi, sgn]

lemma paired_bound (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    |walsh f s y| ≤ avgAll (fun x => |f x y - f (flip i x) y| / 2) := by
  have he (x : Fin t → Bool) :
      walshSign x s * f x y + walshSign (flip i x) s * f (flip i x) y =
      walshSign x s * (f x y - f (flip i x) y) := by rw [sign_flip s i hi x]; ring
  have hu : ∑ x, walshSign x s * f x y =
      (∑ x, walshSign x s * (f x y - f (flip i x) y)) / 2 := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (flip i) (fun x => walshSign x s * f x y)]
    ring
  unfold walsh avgAll
  rw [hu, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^t), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro x _
  rw [abs_mul, show |walshSign x s| = 1 by unfold walshSign; split <;> norm_num, one_mul]

theorem paired_l1 (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (hf : ∀ x, Measurable (f x)) (C : ENNReal)
    (hC : ∀ x, (∫⁻ y, ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) ≤ C) :
    eLpNorm (walsh f s) 1 volume ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (paired_bound s i hi f y)) ?_
  unfold avgAll
  have hpos (y : E2) (x : Fin t → Bool) (_ : x ∈ Finset.univ) : 0 ≤ |f x y - f (flip i x) y| / 2 := by positivity
  simp_rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^t),
    ENNReal.ofReal_sum_of_nonneg (hpos _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun x y => ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) _ (fun x _ => (((hf x).sub (hf (flip i x))).abs.div_const 2).ennreal_ofReal)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hC x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem flip_diff {M : Type} [AddCommGroup M] (i : Fin t) (x : Fin t → Bool)
    (g : Fin t → Bool → M) :
    (∑ j, g j (x j)) - (∑ j, g j (flip i x j)) = g i (x i) - g i (!(x i)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), flip_eq]
  intro j _ hj
  rw [flip_ne x hj, sub_self]

end WalshPair
end SqueezeSense
end

-- ParityUniform
section
open MeasureTheory
namespace SqueezeSense

namespace WalshPair

private lemma center_diff {t : ℕ} (i : Fin t) (a b : Fin t → ℝ)
    (hab : ∀ j, a j^2 + b j^2 ≤ 1) (x : Fin t → Bool) :
    ‖vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j)) -
      vec2 (∑ j, a j * bit (flip i x j)) (∑ j, b j * bit (flip i x j))‖^2 ≤ 1 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    vec2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [flip_diff i x (fun j r => a j * bit r), flip_diff i x (fun j r => b j * bit r)]
  cases hx : x i <;> simpa [bit] using hab i

theorem single_parity (z : ℝ) (hz : 1 ≤ z) (t : ℕ)
    (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) (s : Fin t → Bool)
    (hs : s ≠ zeroStr t) :
    eLpNorm (walsh (pParity (vz z) a b) s) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have hi' : s i = true := by cases h : s i <;> simp [h,zeroStr] at hi ⊢
  refine paired_l1 s i hi' _ (fun x => ?_) _ (fun x => ?_)
  · unfold pParity g2
    fun_prop
  · refine (gauss_pair_l1 z hz _ _ 1 (center_diff i a b hab x)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
    rw [show -(5/2:ℝ) * z^2 * 1 = -5 * z^2 / 2 by ring]
    linarith [Real.exp_pos (-5*z^2/2)]

end WalshPair

theorem parity_uniform : L34 := by
  intro z hz t ht a b hab
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun s hs =>
    WalshPair.single_parity z hz t a b hab s (Finset.mem_filter.mp hs).2) _).trans ?_
  have hcard : (nonzeroStrs t).card = 2 ^ t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hgt : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2 ^ t - 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show 2 ^ t - 1 ≠ 0 by omega)
  have he : ((2 ^ t - 1 : ℕ) : ENNReal) = 2 ^ t - 1 := by
    rw [ENNReal.natCast_sub]; simp
  unfold nonzeroStrs at hcard
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← he, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) := by
  exact (parity_uniform) z hz t ht a b hab
