-- Prove2me | solution 1 for UncloneableBit.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:50:06.812093+00:00
-- url     : https://prove2.me/submissions/3b60cf0f-77d8-425f-b840-d9dfb64828b9

import Mathlib
import Definitions.hex_4b.hex_b8.Def_UncloneableBit_UnitaryGeometry

set_option autoImplicit false

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit AddCircle

namespace L11U

instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance scMat : SecondCountableTopology (Matrix (Fin 1) (Fin 1) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 1 → ℂ))

instance scU : SecondCountableTopology (Matrix.unitaryGroup (Fin 1) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

abbrev Cir := AddCircle (2 * Real.pi)

/-- the point `e^{ix}` of the unit circle -/
noncomputable def zz (x : Cir) : ℂ := fourier 1 x

lemma norm_zz (x : Cir) : ‖zz x‖ = 1 := by
  unfold zz; rw [fourier_one]; exact Circle.norm_coe _

lemma zz_add (x y : Cir) : zz (x + y) = zz x * zz y := by
  unfold zz; simp only [fourier_one]; rw [AddCircle.toCircle_add, Circle.coe_mul]

lemma star_zz_mul (x : Cir) : star (zz x) * zz x = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_zz]
  norm_num

lemma zz_mul_star (x : Cir) : zz x * star (zz x) = 1 := by
  rw [mul_comm]; exact star_zz_mul x

/-- the isomorphism `ℝ/2πℤ → U(1)` -/
noncomputable def Φ (x : Cir) : Matrix.unitaryGroup (Fin 1) ℂ :=
  ⟨Matrix.of fun _ _ => zz x, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, Matrix.one_apply_eq]
    exact zz_mul_star x⟩

@[simp] lemma Φ_apply (x : Cir) (i j : Fin 1) : ((Φ x : Matrix (Fin 1) (Fin 1) ℂ)) i j = zz x := rfl

lemma Φ_add (x y : Cir) : Φ (x + y) = Φ x * Φ y := by
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, zz_add]

lemma Φ_cont : Continuous Φ := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro i; apply continuous_pi; intro j
  exact (fourier 1).continuous

lemma Φ_meas : Measurable Φ := Φ_cont.measurable

lemma Φ_surj : Function.Surjective Φ := by
  intro g
  set z : ℂ := (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 with hz
  have hnorm : ‖z‖ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp g.2
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at h00
    have : z * star z = 1 := by rw [hz]; simpa using h00
    have h2 : (Complex.normSq z : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]; simpa [Complex.star_def] using this
    have h2 : Complex.normSq z = 1 := by exact_mod_cast h2
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg z]
  refine ⟨((Complex.arg z : ℝ) : Cir), ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  simp only [Φ_apply, zz]
  rw [fourier_coe_apply]
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm] at h1
  simp only [Complex.ofReal_one, one_mul] at h1
  have : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ↑(Complex.arg z) / ↑(2 * Real.pi) =
      ↑(Complex.arg z) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [this, h1]
  rfl

instance invHaarImage : ((haarAddCircle : Measure Cir).map Φ).IsMulLeftInvariant := by
  constructor
  intro g
  obtain ⟨α, rfl⟩ := Φ_surj g
  have hm : Measurable (fun x : Matrix.unitaryGroup (Fin 1) ℂ => Φ α * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map hm Φ_meas]
  have : (fun x => Φ α * x) ∘ Φ = Φ ∘ (fun x => α + x) := by
    funext x; simp [Φ_add]
  rw [this, ← Measure.map_map Φ_meas (measurable_const_add α), map_add_left_eq_self]

instance probHaarImage : IsProbabilityMeasure ((haarAddCircle : Measure Cir).map Φ) :=
  Measure.isProbabilityMeasure_map Φ_meas.aemeasurable

lemma haar_eq : haarU (Fin 1) = (haarAddCircle : Measure Cir).map Φ := by
  unfold haarU
  rw [Measure.haarMeasure_unique ((haarAddCircle : Measure Cir).map Φ) ⊤]
  rw [TopologicalSpace.PositiveCompacts.coe_top, measure_univ, one_smul]


/-! ### Polynomials in `u, ū` on the circle -/

lemma fourier_nat (x : Cir) (a : ℕ) : fourier (a : ℤ) x = zz x ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]
    rfl

lemma fourier_negnat (x : Cir) (b : ℕ) : fourier (-(b : ℤ)) x = star (zz x) ^ b := by
  rw [fourier_neg, fourier_nat]
  simp [Complex.star_def, map_pow]

lemma fourier_diff (x : Cir) (a b : ℕ) :
    fourier ((a : ℤ) - b) x = zz x ^ a * star (zz x) ^ b := by
  rw [sub_eq_add_neg, fourier_add, fourier_nat, fourier_negnat]

abbrev V1 := (Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)

instance uniqueFin11 : Unique (Fin 1 × Fin 1) :=
  ⟨⟨((0 : Fin 1), (0 : Fin 1))⟩, fun x => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- the frequency of a monomial -/
def freq (s : V1 →₀ ℕ) : ℤ := (s (Sum.inl (0, 0)) : ℤ) - s (Sum.inr (0, 0))

lemma monomial_val (x : Cir) (s : V1 →₀ ℕ) :
    (s.prod fun v e => (Sum.elim (fun ij : Fin 1 × Fin 1 => ((Φ x : Matrix (Fin 1) (Fin 1) ℂ)) ij.1 ij.2)
      (fun ij => star (((Φ x : Matrix (Fin 1) (Fin 1) ℂ)) ij.1 ij.2)) v) ^ e) = fourier (freq s) x := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Φ_apply]
  rw [Fintype.prod_unique, Fintype.prod_unique, freq, fourier_diff]
  rfl

lemma eval_poly (p : MvPolynomial V1 ℂ) (x : Cir) :
    evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ) =
      ∑ s ∈ p.support, MvPolynomial.coeff s p * fourier (freq s) x := by
  unfold evalUUbar
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [MvPolynomial.eval_monomial, monomial_val]

lemma freq_le (p : MvPolynomial V1 ℂ) (s : V1 →₀ ℕ) (hs : s ∈ p.support) :
    |freq s| ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
  have e1 : ∑ a : Fin 1 × Fin 1, s (Sum.inl a) = s (Sum.inl ((0 : Fin 1), (0 : Fin 1))) := by
    rw [Fintype.sum_unique]; rfl
  have e2 : ∑ a : Fin 1 × Fin 1, s (Sum.inr a) = s (Sum.inr ((0 : Fin 1), (0 : Fin 1))) := by
    rw [Fintype.sum_unique]; rfl
  rw [e1, e2] at h
  have h1 : (s (Sum.inl ((0 : Fin 1), (0 : Fin 1))) : ℤ) + s (Sum.inr ((0 : Fin 1), (0 : Fin 1))) ≤
      p.totalDegree := by exact_mod_cast h
  unfold freq
  rw [abs_le]
  constructor <;> omega

lemma integrable_fourier_mul (c : ℂ) (n : ℤ) :
    Integrable (fun x : Cir => c * fourier n x) haarAddCircle := by
  refine Integrable.of_bound ((continuous_const.mul (fourier n).continuous).aestronglyMeasurable)
    ‖c‖ (Filter.Eventually.of_forall (fun x => ?_))
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

lemma fourierCoeff_poly (p : MvPolynomial V1 ℂ) (K : ℤ) (hK : (p.totalDegree : ℤ) < |K|) :
    fourierCoeff (fun x : Cir => evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) K = 0 := by
  have hfun : (fun x : Cir => evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) =
      ∑ s ∈ p.support, (fun x : Cir => MvPolynomial.coeff s p * fourier (freq s) x) := by
    funext x; rw [eval_poly, Finset.sum_apply]
  rw [hfun, fourierCoeff.sum _ _ (fun s _ => integrable_fourier_mul _ _), Finset.sum_apply]
  refine Finset.sum_eq_zero (fun s hs => ?_)
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  have hne : K ≠ freq s := by
    intro h
    have := freq_le p s hs
    rw [← h] at this
    omega
  simp [Pi.single_apply, hne]


/-! ### The arc `E = {‖U − 1‖ < 1}` -/

/-- the set `E` of the statement for `d = 1`, `ε = 1` -/
def Eset : Set (Matrix.unitaryGroup (Fin 1) ℂ) :=
  {U | frobN ((U : Matrix (Fin 1) (Fin 1) ℂ) - 1) < 1}

lemma frobN_one (X : Matrix (Fin 1) (Fin 1) ℂ) : frobN X = ‖X 0 0‖ := by
  unfold frobN
  have h : ((Xᴴ * X).trace).re = ‖X 0 0‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Finset.sum_singleton]
    have e : (default : Fin 1) = 0 := rfl
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [h]
  simp

lemma zz_coe (t : ℝ) : zz (t : Cir) = Complex.exp (t * Complex.I) := by
  unfold zz
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma norm_exp_sub_one_sq (t : ℝ) : ‖Complex.exp (t * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma cos_gt_iff (t : ℝ) (ht : t ∈ Set.Ioc (-Real.pi) Real.pi) :
    1 / 2 < Real.cos t ↔ t ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
  obtain ⟨h1, h2⟩ := ht
  have hpi := Real.pi_pos
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi → (1 / 2 < Real.cos u ↔ u < Real.pi / 3) := by
    intro u hu0 hu1
    rw [← Real.cos_pi_div_three]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hu0, hu1⟩ hc
      linarith
    · intro h
      exact Real.strictAntiOn_cos ⟨hu0, hu1⟩ ⟨by linarith, by linarith⟩ h
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [key t ht0 h2]
    constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  · rw [← Real.cos_neg, key (-t) (by linarith) (by linarith)]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · intro h; linarith [h.1]

lemma mem_Eset_iff (t : ℝ) (ht : t ∈ Set.Ioc (-Real.pi) Real.pi) :
    Φ (t : Cir) ∈ Eset ↔ t ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
  rw [← cos_gt_iff t ht]
  unfold Eset
  simp only [Set.mem_setOf_eq]
  rw [frobN_one]
  have e : ((Φ (t : Cir) : Matrix (Fin 1) (Fin 1) ℂ) - 1) 0 0 = zz (t : Cir) - 1 := by
    simp [Matrix.sub_apply]
  rw [e, zz_coe]
  have h2 := norm_exp_sub_one_sq t
  have hn := norm_nonneg (Complex.exp (t * Complex.I) - 1)
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

lemma coeff_ind (K : ℤ) (hK : K ≠ 0) :
    fourierCoeff (fun x : Cir => Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x)) K =
      ((Real.sin (K * (Real.pi / 3)) / (Real.pi * K) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ K (-Real.pi)]
  have e1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [e1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hpt : ∀ t ∈ Set.Ioc (-Real.pi) Real.pi,
      fourier (-K) (t : Cir) • Set.indicator Eset (fun _ => (1 : ℂ)) (Φ (t : Cir)) =
        Set.indicator (Set.Ioo (-(Real.pi / 3)) (Real.pi / 3))
          (fun t : ℝ => Complex.exp ((-(K : ℂ) * Complex.I) * t)) t := by
    intro t ht
    by_cases hE : t ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3)
    · rw [Set.indicator_of_mem ((mem_Eset_iff t ht).mpr hE), Set.indicator_of_mem hE,
        smul_eq_mul, mul_one, fourier_coe_apply]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    · rw [Set.indicator_of_notMem (fun h => hE ((mem_Eset_iff t ht).mp h)),
        Set.indicator_of_notMem hE, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, setIntegral_indicator measurableSet_Ioo]
  have hsub : Set.Ioc (-Real.pi) Real.pi ∩ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) =
      Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
    apply Set.inter_eq_right.mpr
    intro t ht
    have hpi := Real.pi_pos
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hc : (-(K : ℂ) * Complex.I) ≠ 0 := by
    have : (K : ℂ) ≠ 0 := by exact_mod_cast hK
    exact mul_ne_zero (neg_ne_zero.mpr this) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  -- (e^{-iKπ/3} - e^{iKπ/3}) / (-iK) = 2 sin(Kπ/3)/K
  have hsin : Complex.exp ((-(K : ℂ) * Complex.I) * ((Real.pi / 3 : ℝ) : ℂ)) -
      Complex.exp ((-(K : ℂ) * Complex.I) * ((-(Real.pi / 3) : ℝ) : ℂ)) =
      -2 * Complex.I * Complex.sin ((K : ℂ) * ((Real.pi / 3 : ℝ) : ℂ)) := by
    rw [Complex.sin, show (-(K : ℂ) * Complex.I) * ((Real.pi / 3 : ℝ) : ℂ) =
      -((K : ℂ) * ((Real.pi / 3 : ℝ) : ℂ)) * Complex.I by ring,
      show (-(K : ℂ) * Complex.I) * ((-(Real.pi / 3) : ℝ) : ℂ) =
      ((K : ℂ) * ((Real.pi / 3 : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  rw [Complex.real_smul]
  push_cast
  field_simp


/-! ### Transfer and the `L²` lower bound -/

lemma Φ_inj : Function.Injective Φ := by
  intro x y h
  have h1 : zz x = zz y := by
    have := congrArg (fun U : Matrix.unitaryGroup (Fin 1) ℂ => (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
    simpa using this
  unfold zz at h1
  rw [fourier_one, fourier_one] at h1
  exact AddCircle.injective_toCircle (Real.two_pi_pos.ne') (Circle.ext h1)

lemma Φ_memb : MeasurableEmbedding Φ :=
  (Φ_cont.isClosedEmbedding Φ_inj).measurableEmbedding

lemma integral_transfer (F : Matrix.unitaryGroup (Fin 1) ℂ → ℝ) :
    ∫ U, F U ∂haarU (Fin 1) = ∫ x, F (Φ x) ∂(haarAddCircle : Measure Cir) := by
  rw [haar_eq, Φ_memb.integral_map]

/-- the error function on the circle -/
noncomputable def errF (p : MvPolynomial V1 ℂ) (x : Cir) : ℂ :=
  Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x) - evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)

lemma Eset_pre : Φ ⁻¹' Eset = {x : Cir | ‖zz x - 1‖ < 1} := by
  ext x
  simp only [Set.mem_preimage, Eset, Set.mem_setOf_eq]
  rw [frobN_one]
  simp [Matrix.sub_apply]

lemma meas_Eset_pre : MeasurableSet (Φ ⁻¹' Eset) := by
  rw [Eset_pre]
  have hc : Continuous fun x : Cir => ‖zz x - 1‖ :=
    ((fourier 1).continuous.sub continuous_const).norm
  exact measurableSet_lt hc.measurable measurable_const

lemma poly_cont (p : MvPolynomial V1 ℂ) :
    Continuous fun x : Cir => evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ) := by
  have : (fun x : Cir => evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) =
      fun x => ∑ s ∈ p.support, MvPolynomial.coeff s p * fourier (freq s) x := by
    funext x; exact eval_poly p x
  rw [this]
  exact continuous_finsetSum _ (fun s _ => continuous_const.mul (fourier _).continuous)

lemma errF_meas (p : MvPolynomial V1 ℂ) : AEStronglyMeasurable (errF p) haarAddCircle := by
  have h1 : (fun x : Cir => Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x)) =
      Set.indicator (Φ ⁻¹' Eset) (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : Φ x ∈ Eset
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Φ ⁻¹' Eset from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Φ ⁻¹' Eset from hx)]
  have hm1 : Measurable (fun x : Cir => Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x)) := by
    rw [h1]; exact measurable_const.indicator meas_Eset_pre
  exact (hm1.sub (poly_cont p).measurable).aestronglyMeasurable

lemma errF_bound (p : MvPolynomial V1 ℂ) (x : Cir) :
    ‖errF p x‖ ≤ 1 + ∑ s ∈ p.support, ‖MvPolynomial.coeff s p‖ := by
  unfold errF
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hx : Φ x ∈ Eset
    · rw [Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx]; simp
  · rw [eval_poly]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

lemma errF_int (p : MvPolynomial V1 ℂ) : Integrable (errF p) haarAddCircle :=
  Integrable.of_bound (errF_meas p) _ (Filter.Eventually.of_forall (errF_bound p))

lemma coeff_errF (p : MvPolynomial V1 ℂ) (K : ℤ) (hK0 : K ≠ 0)
    (hK : (p.totalDegree : ℤ) < |K|) :
    fourierCoeff (errF p) K = ((Real.sin (K * (Real.pi / 3)) / (Real.pi * K) : ℝ) : ℂ) := by
  have hint1 : Integrable (fun x : Cir => Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x))
      haarAddCircle := by
    have := (errF_int p).add ((poly_cont p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp [errF]
  have hint2 : Integrable (fun x : Cir => -evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ))
      haarAddCircle :=
    ((poly_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).neg
  have hsplit : errF p = (fun x : Cir => Set.indicator Eset (fun _ => (1 : ℂ)) (Φ x)) +
      (fun x : Cir => -evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) := by
    funext x; simp [errF, sub_eq_add_neg]
  rw [hsplit, fourierCoeff.add hint1 hint2, Pi.add_apply, coeff_ind K hK0]
  have hneg : (fun x : Cir => -evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) =
      (fun x : Cir => (-1 : ℂ) * evalUUbar p (Φ x : Matrix (Fin 1) (Fin 1) ℂ)) := by
    funext x; ring
  rw [hneg, fourierCoeff.const_mul, fourierCoeff_poly p K hK, mul_zero, add_zero]

/-- `‖f̂(K)‖ ≤ (∫ ‖f‖²)^{1/2}` on the probability space `haarAddCircle` -/
lemma coeff_le (p : MvPolynomial V1 ℂ) (K : ℤ) :
    ‖fourierCoeff (errF p) K‖ ≤
      Real.sqrt (∫ x, ‖errF p x‖ ^ 2 ∂(haarAddCircle : Measure Cir)) := by
  set g : Cir → ℝ := fun x => ‖errF p x‖ with hg
  have hgi : Integrable g haarAddCircle := (errF_int p).norm
  have hB := errF_bound p
  set B := 1 + ∑ s ∈ p.support, ‖MvPolynomial.coeff s p‖ with hBdef
  have hg2i : Integrable (fun x => g x ^ 2) haarAddCircle := by
    refine Integrable.of_bound (hgi.aestronglyMeasurable.pow 2) (B ^ 2)
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have h1 : ‖fourierCoeff (errF p) K‖ ≤ ∫ x, g x ∂(haarAddCircle : Measure Cir) := by
    unfold fourierCoeff
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  set c := ∫ x, g x ∂(haarAddCircle : Measure Cir) with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun x => norm_nonneg _)
  have h2 : c ^ 2 ≤ ∫ x, g x ^ 2 ∂(haarAddCircle : Measure Cir) := by
    have hnn : 0 ≤ ∫ x, (g x - c) ^ 2 ∂(haarAddCircle : Measure Cir) :=
      integral_nonneg (fun x => sq_nonneg _)
    have hexp : ∫ x, (g x - c) ^ 2 ∂(haarAddCircle : Measure Cir) =
        ∫ x, g x ^ 2 ∂(haarAddCircle : Measure Cir) - c ^ 2 := by
      have e : (fun x => (g x - c) ^ 2) = fun x => (g x ^ 2 - (2 * c) * g x) + c ^ 2 := by
        funext x; ring
      rw [e]
      have i1 : ∫ x, ((g x ^ 2 - (2 * c) * g x) + c ^ 2) ∂(haarAddCircle : Measure Cir) =
          ∫ x, (g x ^ 2 - (2 * c) * g x) ∂(haarAddCircle : Measure Cir) +
            ∫ _x, c ^ 2 ∂(haarAddCircle : Measure Cir) :=
        integral_add (hg2i.sub (hgi.const_mul _)) (integrable_const _)
      have i2 : ∫ x, (g x ^ 2 - (2 * c) * g x) ∂(haarAddCircle : Measure Cir) =
          ∫ x, g x ^ 2 ∂(haarAddCircle : Measure Cir) -
            ∫ x, (2 * c) * g x ∂(haarAddCircle : Measure Cir) :=
        integral_sub hg2i (hgi.const_mul _)
      have i3 : ∫ x, (2 * c) * g x ∂(haarAddCircle : Measure Cir) = (2 * c) * c := by
        rw [integral_const_mul]
      have i4 : ∫ _x, c ^ 2 ∂(haarAddCircle : Measure Cir) = c ^ 2 := by simp
      rw [i1, i2, i3, i4]; ring
    linarith
  calc ‖fourierCoeff (errF p) K‖ ≤ c := h1
    _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0).symm
    _ ≤ Real.sqrt (∫ x, g x ^ 2 ∂(haarAddCircle : Measure Cir)) := Real.sqrt_le_sqrt h2


lemma abs_sin_K (q : ℕ) :
    |Real.sin ((((3 * q + 1 : ℕ) : ℤ) : ℝ) * (Real.pi / 3))| = Real.sqrt 3 / 2 := by
  have e : ((((3 * q + 1 : ℕ) : ℤ) : ℝ)) * (Real.pi / 3) = Real.pi / 3 + ((q : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [e, Real.sin_add_int_mul_pi, Real.sin_pi_div_three, abs_mul, abs_zpow, abs_neg, abs_one,
    _root_.one_zpow, one_mul, abs_of_pos (by positivity)]

end L11U

/-- Lemma 11 (corrected: false as printed; the item states its negation), arXiv:2603.08916v2,
p. 11. -/
theorem solution :
    ¬ ∃ L : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε δ : ℝ, 0 < δ → δ < ε → ∀ m : ℕ, 1 / δ < (m : ℝ) →
      ∃ p : MvPolynomial ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ℂ, p.totalDegree ≤ 2 * m ∧
        Real.sqrt (∫ U, ‖Set.indicator
            {U : Matrix.unitaryGroup (Fin d) ℂ | frobN ((U : Matrix (Fin d) (Fin d) ℂ) - 1) < ε}
            (fun _ => (1 : ℂ)) U - evalUUbar p (U : Matrix (Fin d) (Fin d) ℂ)‖ ^ 2
            ∂haarU (Fin d)) ≤ L * Real.exp (-(δ * m / 2)) := by
  rintro ⟨L, hL⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈|L|⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = 1000 * M := ⟨_, rfl⟩
  have hM : |L| < (M : ℝ) := by
    have := Nat.le_ceil |L|
    rw [hMdef]; push_cast; linarith
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈|L|⌉₊]
  have hmR : (m : ℝ) = 1000 * M := by rw [hmdef]; push_cast; ring
  have hm2 : (1 : ℝ) / (1 / 2) < m := by rw [hmR]; nlinarith
  obtain ⟨p, hdeg, hbound⟩ := hL 1 le_rfl 1 (1 / 2) (by norm_num) (by norm_num) m hm2
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = (2 * m + 3) / 3 := ⟨_, rfl⟩
  have hq1 : 2 * m + 1 ≤ 3 * q := by omega
  have hq2 : 3 * q ≤ 2 * m + 3 := by omega
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = ((3 * q + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hKpos : (0 : ℤ) < K := by rw [hKdef]; omega
  have hK0 : K ≠ 0 := hKpos.ne'
  have hKdeg : (p.totalDegree : ℤ) < |K| := by
    rw [abs_of_pos hKpos, hKdef]; omega
  have hcoef := L11U.coeff_errF p K hK0 hKdeg
  have hle := L11U.coeff_le p K
  have htrans := L11U.integral_transfer
    (fun U => ‖Set.indicator L11U.Eset (fun _ => (1 : ℂ)) U -
      evalUUbar p (U : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2)
  have hsame : ∫ U, ‖Set.indicator
            {U : Matrix.unitaryGroup (Fin 1) ℂ | frobN ((U : Matrix (Fin 1) (Fin 1) ℂ) - 1) < 1}
            (fun _ => (1 : ℂ)) U - evalUUbar p (U : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2
            ∂haarU (Fin 1) =
      ∫ x, ‖L11U.errF p x‖ ^ 2 ∂(haarAddCircle : MeasureTheory.Measure L11U.Cir) := htrans
  rw [hsame] at hbound
  -- the lower bound on the Fourier coefficient
  have hKR : (K : ℝ) = 3 * q + 1 := by rw [hKdef]; push_cast; ring
  have hcnorm : ‖fourierCoeff (L11U.errF p) K‖ = Real.sqrt 3 / 2 / (Real.pi * K) := by
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs, abs_div, hKdef, L11U.abs_sin_K q, ← hKdef,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi * K)]
  have hA : Real.sqrt 3 / 2 / (Real.pi * K) ≤ L * Real.exp (-(1 / 2 * (m : ℝ) / 2)) := by
    rw [← hcnorm]; exact hle.trans hbound
  -- numerics
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hs3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hKm : (K : ℝ) ≤ 3 * m := by
    rw [hKR]
    have : ((3 * q : ℕ) : ℝ) ≤ 2 * m + 3 := by exact_mod_cast hq2
    push_cast at this
    nlinarith
  have hKpos' : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hmpos : (0 : ℝ) < m := by rw [hmR]; nlinarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp ((m : ℝ) / 4) := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; exact Real.exp_pos _
  have hexp : Real.exp (-(1 / 2 * (m : ℝ) / 2)) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; congr 1; ring
  rw [hexp] at hA
  have hA2 : Real.sqrt 3 / 2 / (Real.pi * K) * e ≤ L := by
    have := mul_le_mul_of_nonneg_right hA hepos.le
    rwa [mul_assoc, inv_mul_cancel₀ hepos.ne', mul_one] at this
  have hequad : ((m : ℝ) / 4) ^ 2 / 2 ≤ e := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 4)
    rw [he]; nlinarith [sq_nonneg ((m : ℝ) / 4)]
  have hlow : Real.sqrt 3 / 2 / (Real.pi * (3 * m)) ≤ Real.sqrt 3 / 2 / (Real.pi * K) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hKm hpi.le
  have hprod : Real.sqrt 3 / 2 / (Real.pi * (3 * m)) * (((m : ℝ) / 4) ^ 2 / 2) ≤ L := by
    calc Real.sqrt 3 / 2 / (Real.pi * (3 * m)) * (((m : ℝ) / 4) ^ 2 / 2)
        ≤ Real.sqrt 3 / 2 / (Real.pi * K) * e :=
          mul_le_mul hlow hequad (by positivity) (by positivity)
      _ ≤ L := hA2
  have hsimp : Real.sqrt 3 / 2 / (Real.pi * (3 * m)) * (((m : ℝ) / 4) ^ 2 / 2) =
      Real.sqrt 3 * m / (192 * Real.pi) := by
    field_simp
    ring
  rw [hsimp] at hprod
  have hbig : (M : ℝ) < Real.sqrt 3 * m / (192 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity), hmR]
    nlinarith
  have hLabs : L ≤ |L| := le_abs_self L
  linarith
