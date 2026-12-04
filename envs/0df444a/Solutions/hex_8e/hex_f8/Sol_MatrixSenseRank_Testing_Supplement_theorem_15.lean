-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.theorem_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:10:49.888157+00:00
-- url     : https://prove2.me/submissions/babe7d7c-3bca-4dfe-958f-baeb9c19580a

import Mathlib
import Definitions.hex_4e.hex_52.Def_MatrixSenseRank_Testing_Supplement_Experiments
import Theorems.hex_07.hex_7b.Thm_MatrixSenseRank_Testing_fact_19

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixSenseRank.Testing.Supplement.Dev.LB15

local notation "γ" => gaussianReal 0 1

instance pn_prob : IsProbabilityMeasure productNormal := by
  unfold productNormal
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-! ### Lemma 16: two vectors with matching power sums -/

lemma root_sum (m : ℕ) (hm : 0 < m) (d : ℤ) (hd : d.natAbs < m) :
    ∑ j : Fin m, Complex.exp (2 * Real.pi * Complex.I / m) ^ (d * (j.val : ℤ))
      = if d = 0 then (m : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m) with hζ
  split_ifs with h
  · subst h; simp
  have h1 : ζ ^ d ≠ 1 := by
    intro h1
    rw [hz.zpow_eq_one_iff_dvd] at h1
    have := Int.natAbs_dvd_natAbs.mpr h1
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) this
    omega
  have e : ∀ j : Fin m, ζ ^ (d * (j.val : ℤ)) = (ζ ^ d) ^ j.val := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ d) ^ j), geom_sum_eq h1]
  have : (ζ ^ d) ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz.pow_eq_one, one_zpow]
  rw [this, sub_self, zero_div]

noncomputable def ang (m : ℕ) (θ : ℝ) (j : Fin m) : ℝ := θ + 2 * Real.pi * j.val / m

/-- Power sums of cosines at equally spaced angles do not depend on the phase. -/
lemma cos_sum_indep (m s : ℕ) (hs : s < m) (θ θ' : ℝ) :
    ∑ j : Fin m, Real.cos (ang m θ j) ^ s = ∑ j : Fin m, Real.cos (ang m θ' j) ^ s := by
  have hm : 0 < m := by omega
  have key : ∀ φ : ℝ, ((∑ j : Fin m, Real.cos (ang m φ j) ^ s : ℝ) : ℂ)
      = ∑ r ∈ Finset.range (s + 1), if 2 * (r : ℤ) - s = 0 then
          (m : ℂ) * (s.choose r : ℂ) / 2 ^ s else 0 := by
    intro φ
    set ζ := Complex.exp (2 * Real.pi * Complex.I / m) with hζ
    have term : ∀ j : Fin m, ((Real.cos (ang m φ j) ^ s : ℝ) : ℂ)
        = ∑ r ∈ Finset.range (s + 1), (s.choose r : ℂ) / 2 ^ s
            * Complex.exp (((2 * (r : ℤ) - s : ℤ) : ℂ) * φ * Complex.I)
            * ζ ^ ((2 * (r : ℤ) - s) * (j.val : ℤ)) := by
      intro j
      rw [Complex.ofReal_pow, Complex.ofReal_cos, Complex.cos, div_pow, add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrs : r ≤ s := by
        have := Finset.mem_range.mp hr; omega
      have e : Complex.exp ((ang m φ j : ℂ) * Complex.I) ^ r
            * Complex.exp (-(ang m φ j : ℂ) * Complex.I) ^ (s - r)
          = Complex.exp (((2 * (r : ℤ) - s : ℤ) : ℂ) * φ * Complex.I)
            * ζ ^ ((2 * (r : ℤ) - s) * (j.val : ℤ)) := by
        rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        unfold ang
        rw [Nat.cast_sub hrs]
        push_cast
        ring
      rw [e]
      ring
    rw [Complex.ofReal_sum]
    simp only [term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrs : r ≤ s := by
      have := Finset.mem_range.mp hr; omega
    rw [← Finset.mul_sum, hζ, root_sum m hm _ (by omega)]
    split_ifs with h
    · rw [h]
      simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      ring
    · rw [mul_zero]
  have := (key θ).trans (key θ').symm
  exact_mod_cast this

lemma cos_sq_sum (m : ℕ) (hm : 3 ≤ m) (θ : ℝ) :
    ∑ j : Fin m, Real.cos (ang m θ j) ^ 2 = m / 2 := by
  have h1 := cos_sum_indep m 2 (by omega) θ (θ + Real.pi / 2)
  have h2 : ∑ j : Fin m, Real.cos (ang m (θ + Real.pi / 2) j) ^ 2
      = ∑ j : Fin m, (1 - Real.cos (ang m θ j) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ang m (θ + Real.pi / 2) j = ang m θ j + Real.pi / 2 := by
      unfold ang; ring
    rw [e, Real.cos_add_pi_div_two, neg_sq, Real.sin_sq]
  rw [h2, Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  linarith

noncomputable def vec (m : ℕ) (θ : ℝ) (j : Fin m) : ℝ :=
  Real.sqrt (2 / m) * Real.cos (ang m θ j)

lemma vec_sq_le (m : ℕ) (θ : ℝ) (j : Fin m) : vec m θ j ^ 2 ≤ 2 / m := by
  unfold vec
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)

lemma vec_unit (m : ℕ) (hm : 3 ≤ m) (θ : ℝ) : ∑ j, vec m θ j ^ 2 = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  unfold vec
  simp only [mul_pow]
  rw [← Finset.mul_sum, cos_sq_sum m hm, Real.sq_sqrt (by positivity)]
  field_simp

lemma vec_power (m s : ℕ) (hs : s < m) (θ θ' : ℝ) :
    ∑ j, vec m θ j ^ s = ∑ j, vec m θ' j ^ s := by
  unfold vec
  simp only [mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, cos_sum_indep m s hs θ θ']

lemma sin_lower (m q : ℕ) (hm : 3 ≤ m) (hq : ¬ 2 * m ∣ q) :
    Real.sin (Real.pi / (2 * m)) ≤ |Real.sin (Real.pi * q / (2 * m))| := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hpi := Real.pi_pos
  set r := q % (2 * m) with hr
  set l := q / (2 * m) with hl
  have hr0 : r ≠ 0 := fun h => hq (Nat.dvd_of_mod_eq_zero h)
  have hr1 : r < 2 * m := Nat.mod_lt _ (by omega)
  have hq' : (q : ℝ) = r + 2 * m * l := by
    have := Nat.mod_add_div q (2 * m)
    rw [← hr, ← hl] at this
    exact_mod_cast this.symm
  have e : Real.pi * q / (2 * m) = Real.pi * r / (2 * m) + l * Real.pi := by
    rw [hq']; field_simp
  have habs : |Real.sin (Real.pi * q / (2 * m))| = |Real.sin (Real.pi * r / (2 * m))| := by
    rw [e, Real.sin_add_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul]
  rw [habs]
  refine le_trans ?_ (le_abs_self _)
  have hr2 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    exact_mod_cast this
  have hr3 : (r : ℝ) + 1 ≤ 2 * m := by
    have : r + 1 ≤ 2 * m := hr1
    exact_mod_cast this
  have hlow : Real.pi / (2 * m) ≤ Real.pi * r / (2 * m) := by
    gcongr
    exact le_mul_of_one_le_right hpi.le hr2
  have hhigh : Real.pi * r / (2 * m) ≤ Real.pi - Real.pi / (2 * m) := by
    have e2 : Real.pi - Real.pi / (2 * m) = Real.pi * (2 * m - 1) / (2 * m) := by
      field_simp
    rw [e2]
    gcongr
    linarith
  have hsmall : Real.pi / (2 * m) ≤ Real.pi / 2 := by
    gcongr
    have : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    linarith
  have h0 : 0 ≤ Real.pi / (2 * m) := by positivity
  rcases le_total (Real.pi * r / (2 * m)) (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlow
  · rw [← Real.sin_pi_sub (Real.pi * r / (2 * m))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- A phase at which every coordinate is bounded away from zero. -/
lemma vec_far (m : ℕ) (hm : 3 ≤ m) :
    ∃ θ : ℝ, ∀ j : Fin m, Real.sqrt (2 / m) * (1 / m) < |vec m θ j| := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hpi := Real.pi_pos
  have hsin : (1 : ℝ) / m < Real.sin (Real.pi / (2 * m)) := by
    have h1 : 0 < Real.pi / (2 * m) := by positivity
    have h2 : Real.pi / (2 * m) < Real.pi / 2 := by
      gcongr
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h3 := Real.mul_lt_sin h1 h2
    have e : 2 / Real.pi * (Real.pi / (2 * m)) = 1 / m := by field_simp
    rwa [e] at h3
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ j : ℕ, ¬ 2 * m ∣ 4 * j + a := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
    · refine ⟨2, fun j h => ?_⟩
      have h4 : 4 ∣ 4 * j + 2 := dvd_trans ⟨t, by omega⟩ h
      omega
    · refine ⟨1, fun j h => ?_⟩
      have h2 : 2 ∣ 4 * j + 1 := dvd_trans (dvd_mul_right 2 m) h
      omega
  refine ⟨Real.pi / 2 + Real.pi * a / (2 * m), fun j => ?_⟩
  have e : ang m (Real.pi / 2 + Real.pi * a / (2 * m)) j
      = Real.pi * (4 * j.val + a : ℕ) / (2 * m) + Real.pi / 2 := by
    unfold ang
    push_cast
    field_simp
    ring
  unfold vec
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), e, Real.cos_add_pi_div_two, abs_neg]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by positivity))
  exact lt_of_lt_of_le hsin (sin_lower m _ hm (ha j.val))

lemma vec_zero (m : ℕ) (hm : 0 < m) : vec m (Real.pi / 2) ⟨0, hm⟩ = 0 := by
  unfold vec ang
  simp

lemma scale_lt (k : ℕ) (hk : 4 ≤ k) :
    accuracyScale k < Real.sqrt (2 / (k + 1 : ℕ)) * (1 / (k + 1 : ℕ)) := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold accuracyScale
  push_cast
  have hL : 0 ≤ 1 / ((k : ℝ) * Real.sqrt k) := by positivity
  have hR : 0 ≤ Real.sqrt (2 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by positivity
  refine (sq_lt_sq₀ hL hR).mp ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt (by positivity), div_pow]
  have e1 : (1 : ℝ) ^ 2 / ((k : ℝ) ^ 2 * k) = 1 / (k : ℝ) ^ 3 := by ring
  have e2 : 2 / ((k : ℝ) + 1) * (1 ^ 2 / ((k : ℝ) + 1) ^ 2) = 2 / ((k : ℝ) + 1) ^ 3 := by
    field_simp
  rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((k : ℝ) + 1) ≤ 5 / 4 * k := by linarith
  have h2 : ((k : ℝ) + 1) ^ 3 ≤ (5 / 4 * k) ^ 3 := by gcongr
  nlinarith [pow_pos hk0 3]

/-! ### The label density -/

noncomputable def p (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma p_nonneg (x : ℝ) : 0 ≤ p x := gaussianPDFReal_nonneg _ _ _

lemma p_le_one (x : ℝ) : p x ≤ 1 := by
  unfold p gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
    have := Real.pi_gt_three
    linarith
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith [sq_nonneg x]
  exact mul_le_one₀ h1 (Real.exp_pos _).le h2

@[fun_prop]
lemma measurable_p : Measurable p := measurable_gaussianPDFReal _ _

lemma p_shift (y s : ℝ) : p (y - s) = gaussianPDFReal s 1 y := by
  unfold p gaussianPDFReal
  simp

noncomputable abbrev Dm (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi (fun _ => productNormal)

noncomputable def f {m : ℕ} (u : Fin m → ℝ) (y : ℝ) : ℝ := ∫ z, p (y - ∑ i, u i * z i) ∂Dm m

variable {m : ℕ}

lemma f_nonneg (u : Fin m → ℝ) (y : ℝ) : 0 ≤ f u y := integral_nonneg fun _ => p_nonneg _

lemma measurable_f (u : Fin m → ℝ) : Measurable (f u) := by
  have h : Measurable (fun q : ℝ × (Fin m → ℝ) => p (q.1 - ∑ i, u i * q.2 i)) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := Dm m)).measurable

lemma p_integrable_z (u : Fin m → ℝ) (y : ℝ) :
    Integrable (fun z : Fin m → ℝ => p (y - ∑ i, u i * z i)) (Dm m) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (p_nonneg _)]
  exact p_le_one _

lemma mgf_pn (t : ℝ) (ht : |t| < 1) :
    Integrable (fun z => Real.exp (t * z)) productNormal ∧
      ∫ z, Real.exp (t * z) ∂productNormal = (Real.sqrt (1 - t ^ 2))⁻¹ := by
  obtain ⟨h1, h2⟩ := MatrixSenseRank.Testing.fact_19.2.2 t ht
  exact ⟨h1, h2⟩

lemma p_exp (s l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (p (y - s) * Real.exp (l * y))
      = ENNReal.ofReal (Real.exp (s * l + l ^ 2 / 2)) := by
  have hi : Integrable (fun y => Real.exp (l * y)) (gaussianReal s 1) :=
    integrable_exp_mul_gaussianReal l
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (l * y)) ∂gaussianReal s 1
      = ENNReal.ofReal (Real.exp (s * l + l ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    have := congrFun (mgf_id_gaussianReal (μ := s) (v := 1)) l
    simp only [mgf, id, NNReal.coe_one, one_mul] at this
    rw [this]
  rw [← h1, gaussianReal_of_var_ne_zero s one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), p_shift]

/-- Exponential moments of the label density. -/
lemma f_exp (u : Fin m → ℝ) (l : ℝ) (h : ∀ i, |l * u i| < 1) :
    Integrable (fun y => f u y * Real.exp (l * y)) ∧
      ∫ y, f u y * Real.exp (l * y)
        = Real.exp (l ^ 2 / 2) * ∏ i, (Real.sqrt (1 - (l * u i) ^ 2))⁻¹ := by
  set V := Real.exp (l ^ 2 / 2) * ∏ i, (Real.sqrt (1 - (l * u i) ^ 2))⁻¹ with hV
  have hV0 : 0 ≤ V := mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hm : Measurable (fun y => f u y * Real.exp (l * y)) :=
    (measurable_f u).mul (by fun_prop)
  have h0 : ∀ y, 0 ≤ f u y * Real.exp (l * y) :=
    fun y => mul_nonneg (f_nonneg _ _) (Real.exp_pos _).le
  have key : ∫⁻ y, ENNReal.ofReal (f u y * Real.exp (l * y)) = ENNReal.ofReal V := by
    have e1 : ∀ y, ENNReal.ofReal (f u y * Real.exp (l * y))
        = ∫⁻ z, ENNReal.ofReal (p (y - ∑ i, u i * z i) * Real.exp (l * y)) ∂Dm m := by
      intro y
      unfold f
      rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal]
      · exact (p_integrable_z u y).mul_const _
      · exact Eventually.of_forall fun z => mul_nonneg (p_nonneg _) (Real.exp_pos _).le
    simp only [e1]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
      unfold Function.uncurry
      fun_prop))]
    simp only [p_exp]
    have e2 : ∀ z : Fin m → ℝ, Real.exp ((∑ i, u i * z i) * l + l ^ 2 / 2)
        = Real.exp (l ^ 2 / 2) * ∏ i, Real.exp (l * u i * z i) := by
      intro z
      rw [add_comm, Real.exp_add, Finset.sum_mul, Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by ring_nf
    have hint : Integrable (fun z : Fin m → ℝ =>
        Real.exp (l ^ 2 / 2) * ∏ i, Real.exp (l * u i * z i)) (Dm m) :=
      (Integrable.fintype_prod (f := fun i x => Real.exp (l * u i * x))
        (fun i => (mgf_pn _ (h i)).1)).const_mul _
    simp only [e2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)),
      integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ)
        (f := fun i x => Real.exp (l * u i * x))]
    simp only [fun i => (mgf_pn _ (h i)).2]
    rfl
  have hi : Integrable (fun y => f u y * Real.exp (l * y)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), key]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable, key,
    ENNReal.toReal_ofReal hV0]

lemma f_prob (u : Fin m → ℝ) : Integrable (f u) ∧ ∫ y, f u y = 1 := by
  have := f_exp u 0 (fun i => by simp)
  simpa using this

lemma inv_sqrt_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : (Real.sqrt (1 - x))⁻¹ ≤ Real.exp x := by
  have h2 : Real.exp (-x) ≤ Real.sqrt (1 - x) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : Real.exp (-x) ^ 2 = (Real.exp (2 * x))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
    rw [e]
    have h3 : 1 + 2 * x ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x); linarith
    refine le_trans (inv_anti₀ (by linarith) h3) ?_
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := inv_anti₀ (Real.exp_pos (-x)) h2
  rwa [Real.exp_neg, inv_inv] at h4

/-- Unit vectors with small coordinates. -/
structure Spread (u : Fin m → ℝ) : Prop where
  unit : ∑ i, u i ^ 2 = 1
  small : ∀ i, u i ^ 2 ≤ 1 / 2

lemma f_exp_le (u : Fin m → ℝ) (hu : Spread u) (l : ℝ) (hl : l ^ 2 = 1) :
    Integrable (fun y => f u y * Real.exp (l * y)) ∧
      ∫ y, f u y * Real.exp (l * y) ≤ Real.exp (3 / 2) := by
  have hsq : ∀ i, (l * u i) ^ 2 = u i ^ 2 := fun i => by rw [mul_pow, hl, one_mul]
  have habs : ∀ i, |l * u i| < 1 := fun i => by
    rw [← sq_lt_one_iff_abs_lt_one, hsq]
    linarith [hu.small i]
  obtain ⟨h1, h2⟩ := f_exp u l habs
  refine ⟨h1, ?_⟩
  rw [h2, hl]
  have h3 : ∏ i, (Real.sqrt (1 - (l * u i) ^ 2))⁻¹ ≤ ∏ i, Real.exp (u i ^ 2) := by
    refine Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i _ => ?_
    rw [hsq]
    exact inv_sqrt_le _ (sq_nonneg _) (hu.small i)
  rw [← Real.exp_sum, hu.unit] at h3
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  norm_num

noncomputable def Ksqrt : ℝ := Real.exp (3 / 2) + Real.pi

lemma one_le_Ksqrt : 1 ≤ Ksqrt := by
  unfold Ksqrt
  have h1 : 1 ≤ Real.exp (3 / 2) := Real.one_le_exp (by norm_num)
  have := Real.pi_pos
  linarith

lemma sqrt_f (u : Fin m → ℝ) (hu : Spread u) :
    Integrable (fun y => Real.sqrt (f u y)) ∧ ∫ y, Real.sqrt (f u y) ≤ Ksqrt := by
  obtain ⟨a1, b1⟩ := f_exp_le u hu 1 (by norm_num)
  obtain ⟨a2, b2⟩ := f_exp_le u hu (-1) (by norm_num)
  set G : ℝ → ℝ := fun y => (f u y * Real.exp (1 * y) + f u y * Real.exp (-1 * y)
    + 2 * (1 + y ^ 2)⁻¹) / 2 with hG
  have a12 : Integrable (fun y => f u y * Real.exp (1 * y) + f u y * Real.exp (-1 * y)) := a1.add a2
  have a123 : Integrable (fun y => f u y * Real.exp (1 * y) + f u y * Real.exp (-1 * y)
      + 2 * (1 + y ^ 2)⁻¹) := a12.add (integrable_inv_one_add_sq.const_mul 2)
  have hGi : Integrable G := a123.div_const 2
  have hle : ∀ y, Real.sqrt (f u y) ≤ G y := by
    intro y
    have hf := f_nonneg u y
    have hq : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have hc : (1 + y ^ 2) / 2 ≤ Real.exp (1 * y) + Real.exp (-1 * y) := by
      have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
      have h2 : Real.exp |y| ≤ Real.exp (1 * y) + Real.exp (-1 * y) := by
        rw [one_mul, neg_one_mul]
        rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.exp_pos (-y)]
        · linarith [Real.exp_pos y]
      rw [sq_abs] at h1
      linarith [abs_nonneg y]
    set a := f u y * ((1 + y ^ 2) / 2) with ha
    set b := 2 * (1 + y ^ 2)⁻¹ with hb
    have ha0 : 0 ≤ a := mul_nonneg hf (by positivity)
    have hb0 : 0 ≤ b := mul_nonneg two_pos.le (inv_nonneg.mpr hq.le)
    have hab : a * b = f u y := by
      rw [ha, hb]
      field_simp
    have h5 : Real.sqrt (f u y) ≤ (a + b) / 2 := by
      rw [Real.sqrt_le_left (by positivity), ← hab]
      nlinarith [sq_nonneg (a - b)]
    refine h5.trans ?_
    have h6 : a ≤ f u y * Real.exp (1 * y) + f u y * Real.exp (-1 * y) := by
      rw [ha, ← mul_add]
      exact mul_le_mul_of_nonneg_left hc hf
    simp only [hG]
    linarith
  have hsi : Integrable (fun y => Real.sqrt (f u y)) := by
    refine hGi.mono' (measurable_f u).sqrt.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hle y
  refine ⟨hsi, (integral_mono hsi hGi hle).trans ?_⟩
  simp only [hG]
  rw [integral_div, integral_add a12 (integrable_inv_one_add_sq.const_mul 2), integral_add a1 a2,
    integral_const_mul, integral_univ_inv_one_add_sq]
  unfold Ksqrt
  linarith

/-! ### Fourier representation -/

noncomputable def φ (u : Fin m → ℝ) (t : ℝ) : ℝ := ∏ i, (Real.sqrt (1 + u i ^ 2 * t ^ 2))⁻¹

lemma p_fourier (x : ℝ) :
    ((p x : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * x * t) * Complex.exp (-(1 / 2 : ℂ) * t ^ 2) := by
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  rw [fourierIntegral_gaussian hb (x : ℂ)]
  have e1 : (Real.pi : ℂ) / (1 / 2) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by push_cast; ring
  have e3 : -(x : ℂ) ^ 2 / (4 * (1 / 2)) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e3, e2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
    ← Complex.ofReal_exp]
  have e4 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [e4, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold p gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc]
  congr 1
  have h0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  field_simp
  rw [Real.sq_sqrt h0.le]

lemma char_Dm (u : Fin m → ℝ) (t : ℝ) :
    ∫ z, Complex.exp (-(Complex.I * t * (∑ i, u i * z i : ℝ))) ∂Dm m = (φ u t : ℂ) := by
  have e : ∀ z : Fin m → ℝ, Complex.exp (-(Complex.I * t * (∑ i, u i * z i : ℝ)))
      = ∏ i, Complex.exp (Complex.I * ((-(t * u i) : ℝ) : ℂ) * (z i : ℂ)) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i (x : ℝ) => Complex.exp (Complex.I * ((-(t * u i) : ℝ) : ℂ) * (x : ℂ)))]
  simp only [fun i => (MatrixSenseRank.Testing.fact_19.2.1 (-(t * u i))).2]
  unfold φ
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 4
  ring

lemma integrable_gauss_half : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) :=
  integrable_exp_neg_mul_sq (by norm_num)

lemma f_fourier (u : Fin m → ℝ) (y : ℝ) :
    (f u y : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * y * t) * Complex.exp (-(1 / 2 : ℂ) * t ^ 2)
        * (φ u t : ℂ) := by
  unfold f
  rw [← integral_complex_ofReal]
  simp only [p_fourier]
  rw [integral_const_mul]
  congr 1
  have hint : Integrable (Function.uncurry fun (z : Fin m → ℝ) (t : ℝ) =>
      Complex.exp (Complex.I * ((y - ∑ i, u i * z i : ℝ) : ℂ) * t)
        * Complex.exp (-(1 / 2 : ℂ) * t ^ 2)) ((Dm m).prod volume) := by
    refine (integrable_gauss_half.comp_snd (Dm m)).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (Eventually.of_forall fun q => le_of_eq ?_)
    simp only [Function.uncurry]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have e1 : (Complex.I * ((y - ∑ i, u i * q.1 i : ℝ) : ℂ) * (q.2 : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have e2 : (-(1 / 2 : ℂ) * (q.2 : ℂ) ^ 2) = ((-(1 / 2) * q.2 ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, Complex.ofReal_re, Real.exp_zero, one_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : ∀ z : Fin m → ℝ,
      Complex.exp (Complex.I * ((y - ∑ i, u i * z i : ℝ) : ℂ) * t)
        * Complex.exp (-(1 / 2 : ℂ) * t ^ 2)
      = (Complex.exp (Complex.I * y * t) * Complex.exp (-(1 / 2 : ℂ) * t ^ 2))
        * Complex.exp (-(Complex.I * t * (∑ i, u i * z i : ℝ))) := by
    intro z
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, char_Dm]

lemma φ_nonneg (u : Fin m → ℝ) (t : ℝ) : 0 ≤ φ u t :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma φ_le_one (u : Fin m → ℝ) (t : ℝ) : φ u t ≤ 1 := by
  refine Finset.prod_le_one (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i _ => ?_
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
  have := mul_nonneg (sq_nonneg (u i)) (sq_nonneg t)
  linarith

lemma log_φ (u : Fin m → ℝ) (t : ℝ) :
    Real.log (φ u t) = -(1 / 2) * ∑ i, Real.log (1 + u i ^ 2 * t ^ 2) := by
  have h : ∀ i, (0 : ℝ) < 1 + u i ^ 2 * t ^ 2 := fun i => by
    have := mul_nonneg (sq_nonneg (u i)) (sq_nonneg t)
    linarith
  unfold φ
  rw [Real.log_prod (fun i _ => inv_ne_zero (Real.sqrt_pos.mpr (h i)).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_inv, Real.log_sqrt (h i).le]
  ring

lemma φ_pos (u : Fin m → ℝ) (t : ℝ) : 0 < φ u t := by
  refine Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr ?_)
  have := mul_nonneg (sq_nonneg (u i)) (sq_nonneg t)
  linarith

lemma exp_lip (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : |Real.exp a - Real.exp b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a ≤ 0 → b ≤ a → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha h
    rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ a - b by linarith)
    nlinarith
  rcases le_total b a with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a]
    exact key b a hb h

/-- Matching power sums make the characteristic functions agree at low frequencies. -/
lemma φ_close (k : ℕ) (v w : Fin m → ℝ) (hv : ∑ i, v i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1)
    (t : ℝ) (hsv : ∀ i, v i ^ 2 * t ^ 2 ≤ 1 / 2) (hsw : ∀ i, w i ^ 2 * t ^ 2 ≤ 1 / 2)
    (ht : t ^ 2 ≤ k / 4)
    (hpow : ∀ s, s ≤ k → ∑ i, v i ^ s = ∑ i, w i ^ s) :
    |φ v t - φ w t| ≤ k * (1 / 2) ^ (k / 2) := by
  set L := k / 2 with hL
  let S : (Fin m → ℝ) → ℝ := fun u =>
    ∑ i, ∑ j ∈ Finset.range L, (-(u i ^ 2 * t ^ 2)) ^ (j + 1) / (j + 1 : ℝ)
  have hS : S v = S w := by
    have e : ∀ u : Fin m → ℝ, S u = ∑ j ∈ Finset.range L,
        ((-(t ^ 2)) ^ (j + 1) / (j + 1 : ℝ)) * ∑ i, u i ^ (2 * (j + 1)) := by
      intro u
      simp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_mul (u i), show -(u i ^ 2 * t ^ 2) = -(t ^ 2) * u i ^ 2 by ring, mul_pow]
      ring
    rw [e v, e w]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hpow _ (by omega)]
  have bound : ∀ u : Fin m → ℝ, ∑ i, u i ^ 2 = 1 → (∀ i, u i ^ 2 * t ^ 2 ≤ 1 / 2) →
      |S u + ∑ i, Real.log (1 + u i ^ 2 * t ^ 2)| ≤ k / 2 * (1 / 2) ^ L := by
    intro u hu hs
    have h1 : ∀ i, |(∑ j ∈ Finset.range L, (-(u i ^ 2 * t ^ 2)) ^ (j + 1) / (j + 1 : ℝ))
        + Real.log (1 + u i ^ 2 * t ^ 2)| ≤ 2 * (1 / 2) ^ L * (u i ^ 2 * t ^ 2) := by
      intro i
      set y := u i ^ 2 * t ^ 2 with hy
      have hy0 : 0 ≤ y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hy1 : y ≤ 1 / 2 := hs i
      have habs : |(-y)| = y := by rw [abs_neg, abs_of_nonneg hy0]
      have h2 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [habs]; linarith) L
      rw [habs, sub_neg_eq_add] at h2
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith), pow_succ]
      have h3 : y ^ L ≤ (1 / 2) ^ L := pow_le_pow_left₀ hy0 hy1 L
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
      have h5 : y ^ L * y ≤ (1 / 2) ^ L * y := mul_le_mul_of_nonneg_right h3 hy0
      have h6 : (1 / 2) ^ L * y * 1 ≤ (1 / 2) ^ L * y * (2 * (1 - y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h4 hy0)
      nlinarith
    simp only [S]
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul, hu, one_mul]
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
    have := mul_le_mul_of_nonneg_left ht h4
    nlinarith
  have hlog : |Real.log (φ v t) - Real.log (φ w t)| ≤ k / 2 * (1 / 2) ^ L := by
    have a := abs_le.mp (bound v hv hsv)
    have b := abs_le.mp (bound w hw hsw)
    rw [log_φ, log_φ, abs_le]
    rw [hS] at a
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have h := exp_lip (Real.log (φ v t)) (Real.log (φ w t))
    (Real.log_nonpos (φ_nonneg _ _) (φ_le_one _ _))
    (Real.log_nonpos (φ_nonneg _ _) (φ_le_one _ _))
  rw [Real.exp_log (φ_pos _ _), Real.exp_log (φ_pos _ _)] at h
  refine h.trans (hlog.trans ?_)
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by linarith) h4

noncomputable def supBound (k : ℕ) : ℝ := k * (1 / 2) ^ (k / 2) + 2 * Real.exp (-(k : ℝ) / 16)

lemma supBound_nonneg (k : ℕ) : 0 ≤ supBound k := by
  unfold supBound
  positivity

lemma f_sup (k : ℕ) (v w : Fin m → ℝ) (hv : ∑ i, v i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1)
    (hsv : ∀ i, v i ^ 2 * k ≤ 2) (hsw : ∀ i, w i ^ 2 * k ≤ 2)
    (hpow : ∀ s, s ≤ k → ∑ i, v i ^ s = ∑ i, w i ^ s) (y : ℝ) :
    |f v y - f w y| ≤ supBound k := by
  set δ : ℝ := k * (1 / 2) ^ (k / 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set E : ℝ := Real.exp (-(k : ℝ) / 16) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let G : ℝ → ℝ := fun t => δ * Real.exp (-(1 / 2) * t ^ 2) + 2 * E * Real.exp (-(1 / 4) * t ^ 2)
  have hq : Integrable (fun t : ℝ => Real.exp (-(1 / 4) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hGi : Integrable G := (integrable_gauss_half.const_mul δ).add (hq.const_mul (2 * E))
  have hpt : ∀ t : ℝ, Real.exp (-(1 / 2) * t ^ 2) * |φ v t - φ w t| ≤ G t := by
    intro t
    have hG1 : 0 ≤ δ * Real.exp (-(1 / 2) * t ^ 2) := mul_nonneg hδ0 (Real.exp_pos _).le
    have hG2 : 0 ≤ 2 * E * Real.exp (-(1 / 4) * t ^ 2) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    by_cases ht : t ^ 2 ≤ k / 4
    · have hs : ∀ u : Fin m → ℝ, (∀ i, u i ^ 2 * k ≤ 2) → ∀ i, u i ^ 2 * t ^ 2 ≤ 1 / 2 := by
        intro u hu i
        have := mul_le_mul_of_nonneg_left ht (sq_nonneg (u i))
        have := hu i
        nlinarith
      have h := φ_close k v w hv hw t (hs v hsv) (hs w hsw) ht hpow
      have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(1 / 2) * t ^ 2)).le
      simp only [G]
      linarith
    · have h2 : |φ v t - φ w t| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [φ_nonneg v t, φ_nonneg w t, φ_le_one v t, φ_le_one w t]
      have h3 : Real.exp (-(1 / 2) * t ^ 2) ≤ E * Real.exp (-(1 / 4) * t ^ 2) := by
        rw [hE, ← Real.exp_add, Real.exp_le_exp]
        have : (k : ℝ) / 4 < t ^ 2 := not_le.mp ht
        linarith
      have h4 := mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg hE0.le (Real.exp_pos _).le)
      simp only [G]
      nlinarith [h4]
  have hint : ∀ u : Fin m → ℝ, Integrable (fun t : ℝ =>
      Complex.exp (Complex.I * y * t) * Complex.exp (-(1 / 2 : ℂ) * t ^ 2) * (φ u t : ℂ)) := by
    intro u
    have hφm : Measurable (φ u) := by unfold φ; fun_prop
    refine integrable_gauss_half.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (φ_nonneg _ _)]
    have e1 : (Complex.I * (y : ℂ) * (t : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have e2 : (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) = ((-(1 / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, Complex.ofReal_re, Real.exp_zero, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (φ_le_one _ _)
  have hdiff : ((f v y - f w y : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * y * t) * Complex.exp (-(1 / 2 : ℂ) * t ^ 2)
        * ((φ v t - φ w t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, f_fourier, f_fourier, ← mul_sub, ← integral_sub (hint v) (hint w)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    push_cast
    ring
  have hnorm : |f v y - f w y| ≤ (2 * Real.pi)⁻¹ * ∫ t, G t := by
    have h := congrArg (fun z : ℂ => ‖z‖) hdiff
    simp only [Complex.norm_real, Real.norm_eq_abs] at h
    rw [h, norm_mul]
    have e : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine norm_integral_le_of_norm_le hGi (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    have e1 : (Complex.I * (y : ℂ) * (t : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have e2 : (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) = ((-(1 / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, Complex.ofReal_re, Real.exp_zero, one_mul]
    exact hpt t
  refine hnorm.trans ?_
  have hG : ∫ t, G t = δ * Real.sqrt (2 * Real.pi) + 2 * E * Real.sqrt (4 * Real.pi) := by
    simp only [G]
    rw [integral_add (integrable_gauss_half.const_mul δ) (hq.const_mul (2 * E)),
      integral_const_mul, integral_const_mul, integral_gaussian, integral_gaussian]
    congr 3
    · ring
    · ring
  rw [hG, inv_mul_le_iff₀ (by positivity)]
  have hpi := Real.pi_gt_three
  have s1 : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have s2 : Real.sqrt (4 * Real.pi) ≤ 2 * Real.pi := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have a := mul_le_mul_of_nonneg_left s1 hδ0
  have b := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 2 * E by linarith)
  unfold supBound
  rw [← hδ, ← hE]
  nlinarith

noncomputable def l1Bound (k : ℕ) : ℝ :=
  2 * k * supBound k + Real.exp (-(k : ℝ)) * (4 * Real.exp (3 / 2))

/-- Lemma 18: the two label densities are close in `L¹`. -/
lemma f_l1 (k : ℕ) (v w : Fin m → ℝ) (hv : Spread v) (hw : Spread w)
    (hsv : ∀ i, v i ^ 2 * k ≤ 2) (hsw : ∀ i, w i ^ 2 * k ≤ 2)
    (hpow : ∀ s, s ≤ k → ∑ i, v i ^ s = ∑ i, w i ^ s) :
    ∫ y, |f v y - f w y| ≤ l1Bound k := by
  obtain ⟨a1, b1⟩ := f_exp_le v hv 1 (by norm_num)
  obtain ⟨a2, b2⟩ := f_exp_le v hv (-1) (by norm_num)
  obtain ⟨a3, b3⟩ := f_exp_le w hw 1 (by norm_num)
  obtain ⟨a4, b4⟩ := f_exp_le w hw (-1) (by norm_num)
  set M := supBound k with hM
  have hM0 : 0 ≤ M := supBound_nonneg k
  set H : ℝ → ℝ := fun y => f v y * Real.exp (1 * y) + f v y * Real.exp (-1 * y)
    + f w y * Real.exp (1 * y) + f w y * Real.exp (-1 * y) with hH
  have h12 : Integrable (fun y => f v y * Real.exp (1 * y) + f v y * Real.exp (-1 * y)) :=
    a1.add a2
  have h123 : Integrable (fun y => f v y * Real.exp (1 * y) + f v y * Real.exp (-1 * y)
      + f w y * Real.exp (1 * y)) := h12.add a3
  have hHi : Integrable H := h123.add a4
  have hHint : ∫ y, H y ≤ 4 * Real.exp (3 / 2) := by
    simp only [hH]
    rw [integral_add h123 a4, integral_add h12 a3, integral_add a1 a2]
    linarith
  set I : ℝ → ℝ := (Set.Icc (-(k : ℝ)) k).indicator (fun _ => M) with hI
  have hIi : Integrable I := by
    rw [hI, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have hIint : ∫ y, I y = 2 * k * M := by
    rw [hI, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le
      (by linarith [Nat.cast_nonneg (α := ℝ) k]), smul_eq_mul]
    ring
  have hpt : ∀ y, |f v y - f w y| ≤ I y + Real.exp (-(k : ℝ)) * H y := by
    intro y
    have n1 := f_nonneg v y
    have n2 := f_nonneg w y
    have hH0 : 0 ≤ H y := by
      simp only [hH]
      have := (Real.exp_pos (1 * y)).le
      have := (Real.exp_pos (-1 * y)).le
      positivity
    by_cases hy : y ∈ Set.Icc (-(k : ℝ)) k
    · rw [hI, Set.indicator_of_mem hy]
      have := f_sup k v w hv.unit hw.unit hsv hsw hpow y
      have := mul_nonneg (Real.exp_pos (-(k : ℝ))).le hH0
      linarith
    · rw [hI, Set.indicator_of_notMem hy, zero_add]
      have h1 : |f v y - f w y| ≤ f v y + f w y := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : 1 ≤ Real.exp (-(k : ℝ)) * (Real.exp (1 * y) + Real.exp (-1 * y)) := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        have p1 := (Real.exp_pos (-(k : ℝ))).le
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]
        rcases hy with hy | hy
        · have : 1 ≤ Real.exp (-(k : ℝ) + -1 * y) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (-(k : ℝ) + 1 * y)]
        · have : 1 ≤ Real.exp (-(k : ℝ) + 1 * y) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (-(k : ℝ) + -1 * y)]
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left h2 (add_nonneg n1 n2)
      simp only [hH]
      nlinarith
  have hsum : Integrable (fun y => I y + Real.exp (-(k : ℝ)) * H y) := hIi.add (hHi.const_mul _)
  have hli : Integrable (fun y => |f v y - f w y|) := ((f_prob v).1.sub (f_prob w).1).abs
  refine (integral_mono hli hsum hpt).trans ?_
  rw [integral_add hIi (hHi.const_mul _), integral_const_mul, hIint]
  unfold l1Bound
  rw [← hM]
  have := mul_le_mul_of_nonneg_left hHint (Real.exp_pos (-(k : ℝ))).le
  linarith

lemma l1Bound_small : ∀ᶠ k : ℕ in atTop, Real.exp (k / 64) * l1Bound k ≤ 1 / 100 := by
  set C : ℝ := 8 + 4 * Real.exp (3 / 2) with hC
  have hC0 : 0 < C := by positivity
  have ht : Tendsto (fun x : ℝ => C * (x ^ (2 : ℝ) * Real.exp (-(3 / 64) * x))) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (3 / 64) (by norm_num)).const_mul C
    rwa [mul_zero] at this
  have h1 := (ht.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (show (0 : ℝ) < 1 / 100 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 1] with k hk hk1
  refine le_trans ?_ hk
  simp only [Function.comp]
  rw [Real.rpow_two]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set E : ℝ := Real.exp (-(k : ℝ) / 16) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hpow : (1 / 2 : ℝ) ^ (k / 2) ≤ 2 * E := by
    have h2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
      have : k ≤ 2 * (k / 2) + 1 := by omega
      exact_mod_cast this
    have hl := Real.log_two_gt_d9
    have e : (1 / 2 : ℝ) ^ (k / 2) = Real.exp (-(((k / 2 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    have e2 : 2 * E = Real.exp (Real.log 2 + -(k : ℝ) / 16) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [e, e2, Real.exp_le_exp]
    have h3 : (k : ℝ) / 16 ≤ ((k / 2 : ℕ) : ℝ) * Real.log 2 + Real.log 2 := by
      have h4 : 0 ≤ (((k / 2 : ℕ) : ℝ) + 1) * (Real.log 2 - 1 / 2) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith
  have hexp : Real.exp (-(k : ℝ)) ≤ E := by
    rw [hE, Real.exp_le_exp]
    linarith
  have hB : l1Bound k ≤ C * (k : ℝ) ^ 2 * E := by
    unfold l1Bound supBound
    rw [← hE]
    have hk0 : (0 : ℝ) ≤ k := by linarith
    have a : (k : ℝ) * (1 / 2) ^ (k / 2) ≤ k * (2 * E) := mul_le_mul_of_nonneg_left hpow hk0
    have b : 2 * (k : ℝ) * (k * (1 / 2) ^ (k / 2) + 2 * E) ≤ 2 * k * (k * (2 * E) + 2 * E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have c := mul_le_mul_of_nonneg_right hexp
      (show (0 : ℝ) ≤ 4 * Real.exp (3 / 2) by positivity)
    have hk2 : (k : ℝ) ≤ k ^ 2 := by nlinarith
    have hk3 : (1 : ℝ) ≤ k ^ 2 := by nlinarith
    have d : E * (4 * Real.exp (3 / 2)) ≤ (k : ℝ) ^ 2 * (E * (4 * Real.exp (3 / 2))) :=
      le_mul_of_one_le_left (by positivity) hk3
    have e := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ 4 * E by linarith)
    rw [hC]
    nlinarith
  refine (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le).trans (le_of_eq ?_)
  have e : Real.exp (-(3 / 64) * (k : ℝ)) = Real.exp (k / 64) * E := by
    rw [hE, ← Real.exp_add]
    ring_nf
  rw [e]
  ring

end MatrixSenseRank.Testing.Supplement.Dev.LB15
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixSenseRank.Testing.Supplement.Dev.T15

open MatrixSenseRank.Testing.Supplement.Dev.LB15

local notation "γ" => gaussianReal 0 1

/-- Reading an i.i.d. vector along distinct coordinates gives an i.i.d. vector. -/
lemma pi_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ → ι) (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (Measure.pi (fun _ => productNormal))
      (Measure.pi (fun _ => productNormal)) := by
  classical
  have hm : Measurable (fun x : ι → ℝ => x ∘ e) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set S : ι → Set ℝ := Function.extend e s (fun _ => Set.univ) with hS
  have hpre : (fun x : ι → ℝ => x ∘ e) ⁻¹' (Set.univ.pi s) = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro h i
      by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hS, he.extend_apply]
        exact h j
      · rw [hS, Function.extend_apply' _ _ _ hi]
        trivial
    · intro h j
      have := h (e j)
      rwa [hS, he.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun i hi => ?_) (fun j => ?_)
  · rw [hS, Function.extend_apply' _ _ _ (by simpa using hi)]
    exact measure_univ
  · rw [hS, he.extend_apply]

/-- Pointwise telescoping bound for a difference of products. -/
lemma tele {ι : Type*} [LinearOrder ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (S : Finset ι) :
    |∏ s ∈ S, a s - ∏ s ∈ S, b s|
      ≤ ∑ t ∈ S, ∏ s ∈ S, (if s < t then b s else if s = t then |a s - b s| else a s) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hx ih =>
    have hxS : x ∉ S := fun h => lt_irrefl _ (hx x h)
    rw [Finset.prod_insert hxS, Finset.prod_insert hxS, Finset.sum_insert hxS]
    have hlast : ∏ s ∈ insert x S, (if s < x then b s else if s = x then |a s - b s| else a s)
        = |a x - b x| * ∏ s ∈ S, b s := by
      rw [Finset.prod_insert hxS, if_neg (lt_irrefl _), if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun s hs => if_pos (hx s hs)
    have hrest : ∑ t ∈ S, ∏ s ∈ insert x S,
          (if s < t then b s else if s = t then |a s - b s| else a s)
        = a x * ∑ t ∈ S, ∏ s ∈ S, (if s < t then b s else if s = t then |a s - b s| else a s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_insert hxS, if_neg (not_lt.mpr (hx t ht).le), if_neg (hx t ht).ne']
    rw [hlast, hrest]
    have e : a x * ∏ s ∈ S, a s - b x * ∏ s ∈ S, b s
        = a x * (∏ s ∈ S, a s - ∏ s ∈ S, b s) + (a x - b x) * ∏ s ∈ S, b s := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ha x),
      abs_of_nonneg (Finset.prod_nonneg fun s _ => hb s), add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (ha x))

lemma prod_l1 (T : ℕ) (a b : ℝ → ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hai : Integrable a) (hbi : Integrable b) (ha1 : ∫ y, a y = 1) (hb1 : ∫ y, b y = 1) :
    ∫ y : Fin T → ℝ, |∏ t, a (y t) - ∏ t, b (y t)| ≤ T * ∫ y, |a y - b y| := by
  set h : Fin T → Fin T → ℝ → ℝ := fun t s x =>
    if s < t then b x else if s = t then |a x - b x| else a x with hh
  have hint : ∀ t s, Integrable (h t s) := by
    intro t s
    simp only [hh]
    split_ifs
    exacts [hbi, (hai.sub hbi).abs, hai]
  have hval : ∀ t : Fin T, ∫ y : Fin T → ℝ, ∏ s, h t s (y s) = ∫ x, |a x - b x| := by
    intro t
    rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (f := fun s x => h t s x),
      Finset.prod_eq_single t]
    · simp only [hh, lt_irrefl, if_false, if_true]
    · intro s _ hs
      simp only [hh]
      split_ifs
      exacts [hb1, ha1]
    · intro hc
      exact absurd (Finset.mem_univ t) hc
  have hpi : ∀ t, Integrable (fun y : Fin T → ℝ => ∏ s, h t s (y s)) := fun t =>
    Integrable.fintype_prod (f := fun s x => h t s x) (fun s => hint t s)
  have hA : Integrable (fun y : Fin T → ℝ => ∏ t, a (y t)) :=
    Integrable.fintype_prod (f := fun _ x => a x) (fun _ => hai)
  have hB : Integrable (fun y : Fin T → ℝ => ∏ t, b (y t)) :=
    Integrable.fintype_prod (f := fun _ x => b x) (fun _ => hbi)
  have hS : Integrable (fun y : Fin T → ℝ => ∑ t, ∏ s, h t s (y s)) :=
    integrable_finsetSum _ fun t _ => hpi t
  have hD : Integrable (fun y : Fin T → ℝ => |∏ t, a (y t) - ∏ t, b (y t)|) := (hA.sub hB).abs
  refine (integral_mono hD hS fun y => ?_).trans (le_of_eq ?_)
  · exact tele (fun t => a (y t)) (fun t => b (y t)) (fun _ => ha _) (fun _ => hb _) Finset.univ
  · rw [integral_finsetSum _ fun t _ => hpi t]
    simp only [hval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Shifting i.i.d. standard Gaussians is integration against the product density. -/
lemma shift_pi {T : ℕ} (s : Fin T → ℝ) (F : (Fin T → ℝ) → ℝ) (hF : Measurable F) :
    ∫ g, F (fun t => s t + g t) ∂Measure.pi (fun _ : Fin T => γ)
      = ∫ y, F y * ∏ t, p (y t - s t) := by
  have hmap : Measure.map (fun g : Fin T → ℝ => fun t => s t + g t) (Measure.pi (fun _ => γ))
      = Measure.pi (fun t => gaussianReal (s t) 1) := by
    have h1 : ∀ t, Measure.map (fun x => s t + x) γ = gaussianReal (s t) 1 := fun t => by
      rw [gaussianReal_map_const_add, zero_add]
    have : ∀ t, SigmaFinite (Measure.map (fun x => s t + x) γ) := fun t => by
      rw [h1]; infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : Fin T => γ) (f := fun t x => s t + x)
      (fun t => (measurable_const_add (s t)).aemeasurable)]
    congr 1
    funext t
    exact h1 t
  have hd : Measure.pi (fun t => gaussianReal (s t) 1)
      = (volume : Measure (Fin T → ℝ)).withDensity
          (fun y => ENNReal.ofReal (∏ t, p (y t - s t))) := by
    refine Measure.pi_eq fun S hS => ?_
    have hbox : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
    have hi : Integrable (fun y : Fin T → ℝ => ∏ t, p (y t - s t)) := by
      refine Integrable.fintype_prod (f := fun t x => p (x - s t)) fun t => ?_
      simp only [p_shift]
      exact integrable_gaussianPDFReal _ _
    have h0 : ∀ y : Fin T → ℝ, 0 ≤ ∏ t, p (y t - s t) :=
      fun y => Finset.prod_nonneg fun _ _ => p_nonneg _
    rw [withDensity_apply _ hbox,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall h0),
      volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun t x => p (x - s t)),
      ENNReal.ofReal_prod_of_nonneg (fun t _ => integral_nonneg fun _ => p_nonneg _)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [gaussianReal_apply_eq_integral _ one_ne_zero]
    simp only [p_shift]
  have hm : Measurable (fun g : Fin T → ℝ => fun t => s t + g t) := by fun_prop
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, hmap, hd,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => p_nonneg _), mul_comm]

variable {n T m B : ℕ}

noncomputable abbrev Q (T n : ℕ) : Measure (Fin T → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin T => Dm n)

noncomputable def Afun (test : StatisticalTest ((Fin n → ℝ) × ℝ) T)
    (X : Fin T → Fin n → ℝ) (y : Fin T → ℝ) : ℝ := test.accept (fun t => (X t, y t))

lemma measurable_accept (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) :
    Measurable test.accept := by
  unfold StatisticalTest.accept
  exact (test.val.measurable_coe (measurableSet_singleton true)).ennreal_toReal

lemma measurable_Afun (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) :
    Measurable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) => Afun test q.1 q.2) := by
  have h : Measurable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) =>
      fun t => ((q.1 t, q.2 t) : (Fin n → ℝ) × ℝ)) := by fun_prop
  exact (measurable_accept test).comp h

lemma Afun_bounds (test : StatisticalTest ((Fin n → ℝ) × ℝ) T)
    (X : Fin T → Fin n → ℝ) (y : Fin T → ℝ) : 0 ≤ Afun test X y ∧ Afun test X y ≤ 1 := by
  have : IsMarkovKernel test.val := test.property
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold Afun StatisticalTest.accept
  have h : test.val (fun t => (X t, y t)) {true} ≤ 1 := prob_le_one
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

lemma acceptance_eq (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) (w : Fin n → ℝ) :
    acceptance test (vectorObservationLaw w)
      = ∫ X, (∫ y, Afun test X y * ∏ t, p (y t - ∑ i, w i * X t i)) ∂Q T n := by
  have : IsMarkovKernel test.val := test.property
  set h : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun q => (q.1, linearLabel w q) with hh
  have hm : Measurable h := by
    simp only [hh]
    unfold linearLabel
    fun_prop
  have hlaw : vectorObservationLaw w = Measure.map h ((Dm n).prod γ) := rfl
  have hP : IsProbabilityMeasure (Measure.map h ((Dm n).prod γ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have mp := measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin T)
    (fun _ => Dm n) (fun _ => γ)
  set G : (Fin T → Fin n → ℝ) × (Fin T → ℝ) → ℝ :=
    fun q => Afun test q.1 (fun t => (∑ i, w i * q.1 t i) + q.2 t) with hG
  have hGm : Measurable G := by
    have h2 : Measurable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) =>
        (q.1, fun t => (∑ i, w i * q.1 t i) + q.2 t)) := by fun_prop
    exact (measurable_Afun test).comp h2
  have hGi : Integrable G ((Q T n).prod (Measure.pi fun _ : Fin T => γ)) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Afun_bounds _ _ _).1]
    exact (Afun_bounds _ _ _).2
  have hpm : Measurable (fun z : Fin T → (Fin n → ℝ) × ℝ => fun t => h (z t)) :=
    measurable_pi_iff.mpr fun t => hm.comp (measurable_pi_apply t)
  unfold acceptance
  rw [hlaw, ← Measure.pi_map_pi (μ := fun _ : Fin T => (Dm n).prod γ) (f := fun _ => h)
    (fun _ => hm.aemeasurable),
    integral_map hpm.aemeasurable (measurable_accept test).aestronglyMeasurable]
  have e : (fun z : Fin T → (Fin n → ℝ) × ℝ => test.accept (fun t => h (z t)))
      = fun z => G (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin T) z) := rfl
  rw [e, mp.integral_comp', integral_prod _ hGi]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have h3 : Measurable (fun y : Fin T → ℝ => Afun test X y) :=
    (measurable_Afun test).comp measurable_prodMk_left
  exact shift_pi (fun t => ∑ i, w i * X t i) (fun y => Afun test X y) h3

/-- The coordinate of position `j` in block `b`. -/
def blk (h : B * m ≤ n) (b : Fin B) (j : Fin m) : Fin n :=
  Fin.castLE h (finProdFinEquiv (b, j))

lemma blk_inj2 (h : B * m ≤ n) (b c : Fin B) (i j : Fin m) (e : blk h b i = blk h c j) :
    b = c ∧ i = j := by
  have := finProdFinEquiv.injective (Fin.castLE_injective h e)
  exact Prod.mk.inj this

lemma blk_inj (h : B * m ≤ n) (b : Fin B) : Function.Injective (blk h b) :=
  fun _ _ e => (blk_inj2 h _ _ _ _ e).2

noncomputable def ψ (h : B * m ≤ n) (u : Fin m → ℝ) (b : Fin B)
    (X : Fin T → Fin n → ℝ) (y : Fin T → ℝ) : ℝ :=
  ∏ t, p (y t - ∑ j, u j * X t (blk h b j))

noncomputable def μf (u : Fin m → ℝ) (y : Fin T → ℝ) : ℝ := ∏ t, f u (y t)

variable (h : B * m ≤ n) (u : Fin m → ℝ)

lemma ψ_bounds (b : Fin B) (X : Fin T → Fin n → ℝ) (y : Fin T → ℝ) :
    0 ≤ ψ h u b X y ∧ ψ h u b X y ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => p_nonneg _,
    Finset.prod_le_one (fun _ _ => p_nonneg _) fun _ _ => p_le_one _⟩

lemma measurable_ψ (b : Fin B) :
    Measurable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) => ψ h u b q.1 q.2) := by
  unfold ψ
  fun_prop

lemma measurable_ψ_X (b : Fin B) (y : Fin T → ℝ) :
    Measurable (fun X : Fin T → Fin n → ℝ => ψ h u b X y) := by
  unfold ψ
  fun_prop

lemma ψ_integrable_X (b : Fin B) (y : Fin T → ℝ) :
    Integrable (fun X => ψ h u b X y) (Q T n) := by
  refine Integrable.of_bound (measurable_ψ_X h u b y).aestronglyMeasurable
    1 (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ψ_bounds _ _ _ _ _).1]
  exact (ψ_bounds _ _ _ _ _).2

lemma ψψ_integrable (b c : Fin B) (y : Fin T → ℝ) :
    Integrable (fun X => ψ h u b X y * ψ h u c X y) (Q T n) := by
  refine (ψ_integrable_X h u c y).bdd_mul (c := 1)
    (ψ_integrable_X h u b y).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ψ_bounds _ _ _ _ _).1]
  exact (ψ_bounds _ _ _ _ _).2

lemma ψ_mean (b : Fin B) (y : Fin T → ℝ) : ∫ X, ψ h u b X y ∂Q T n = μf u y := by
  unfold ψ μf
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun t (x : Fin n → ℝ) => p (y t - ∑ j, u j * x (blk h b j)))]
  refine Finset.prod_congr rfl fun t _ => ?_
  have mp := pi_comp (blk h b) (blk_inj h b)
  have hm : Measurable (fun z : Fin m → ℝ => p (y t - ∑ j, u j * z j)) := by fun_prop
  have := integral_map (μ := Dm n) mp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [mp.map_eq] at this
  exact this.symm

lemma ψ_cross (b c : Fin B) (hbc : b ≠ c) (y : Fin T → ℝ) :
    ∫ X, ψ h u b X y * ψ h u c X y ∂Q T n = μf u y * μf u y := by
  unfold ψ μf
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun t (x : Fin n → ℝ) => p (y t - ∑ j, u j * x (blk h b j))
      * p (y t - ∑ j, u j * x (blk h c j)))]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hinj : Function.Injective (Sum.elim (blk h b) (blk h c)) :=
    (blk_inj h b).sumElim (blk_inj h c) fun i j e => hbc (blk_inj2 h _ _ _ _ e).1
  have mp1 := pi_comp (Sum.elim (blk h b) (blk h c)) hinj
  have mp2 := measurePreserving_sumPiEquivProdPi (ι := Fin m) (ι' := Fin m)
    (X := fun _ => ℝ) (fun _ => productNormal)
  have mp := mp2.comp mp1
  have hm : Measurable (fun z : (Fin m → ℝ) × (Fin m → ℝ) =>
      p (y t - ∑ j, u j * z.1 j) * p (y t - ∑ j, u j * z.2 j)) := by fun_prop
  have := integral_map (μ := Dm n) mp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [mp.map_eq] at this
  refine this.symm.trans ?_
  exact integral_prod_mul (μ := Dm m) (ν := Dm m)
    (fun z => p (y t - ∑ j, u j * z j)) (fun z => p (y t - ∑ j, u j * z j))

lemma μf_nonneg (y : Fin T → ℝ) : 0 ≤ μf u y := Finset.prod_nonneg fun _ _ => f_nonneg _ _

/-- The pointwise variance bound for the empirical mixture. -/
lemma mixture_l1 (hB : 0 < B) (y : Fin T → ℝ) :
    ∫ X, |(∑ b, ψ h u b X y) / B - μf u y| ∂Q T n
      ≤ (∏ t, Real.sqrt (f u (y t))) / Real.sqrt B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  set M := μf u y with hM
  have hM0 : 0 ≤ M := μf_nonneg u y
  set d : Fin B → (Fin T → Fin n → ℝ) → ℝ := fun b X => ψ h u b X y - M with hd
  have hdd : ∀ b c, Integrable (fun X => d b X * d c X) (Q T n) := by
    intro b c
    have e : (fun X => d b X * d c X) = fun X => ψ h u b X y * ψ h u c X y
        - M * ψ h u b X y - M * ψ h u c X y + M * M := by
      funext X; simp only [hd]; ring
    rw [e]
    exact (((ψψ_integrable h u b c y).sub ((ψ_integrable_X h u b y).const_mul M)).sub
      ((ψ_integrable_X h u c y).const_mul M)).add (integrable_const _)
  have hval : ∀ b c, ∫ X, d b X * d c X ∂Q T n
      = (∫ X, ψ h u b X y * ψ h u c X y ∂Q T n) - M * M := by
    intro b c
    have e : (fun X => d b X * d c X) = fun X => ψ h u b X y * ψ h u c X y
        - M * ψ h u b X y - M * ψ h u c X y + M * M := by
      funext X; simp only [hd]; ring
    have i1 : Integrable (fun X => ψ h u b X y * ψ h u c X y - M * ψ h u b X y) (Q T n) :=
      (ψψ_integrable h u b c y).sub ((ψ_integrable_X h u b y).const_mul M)
    have i2 : Integrable (fun X => ψ h u b X y * ψ h u c X y - M * ψ h u b X y
        - M * ψ h u c X y) (Q T n) := i1.sub ((ψ_integrable_X h u c y).const_mul M)
    rw [e, integral_add i2 (integrable_const _),
      integral_sub i1 ((ψ_integrable_X h u c y).const_mul M),
      integral_sub (ψψ_integrable h u b c y) ((ψ_integrable_X h u b y).const_mul M),
      integral_const_mul, integral_const_mul, ψ_mean, ψ_mean, ← hM, integral_const,
      probReal_univ, one_smul]
    ring
  have hrow : ∀ b, ∑ c, ∫ X, d b X * d c X ∂Q T n ≤ M := by
    intro b
    rw [Finset.sum_eq_single b]
    · rw [hval]
      have h1 : ∫ X, ψ h u b X y * ψ h u b X y ∂Q T n ≤ M := by
        rw [hM, ← ψ_mean h u b y]
        refine integral_mono (ψψ_integrable h u b b y) (ψ_integrable_X h u b y) fun X => ?_
        exact mul_le_of_le_one_left (ψ_bounds _ _ _ _ _).1 (ψ_bounds _ _ _ _ _).2
      linarith [mul_nonneg hM0 hM0]
    · intro c _ hc
      rw [hval, ψ_cross h u b c hc.symm, ← hM, sub_self]
    · intro hc
      exact absurd (Finset.mem_univ b) hc
  set Z : (Fin T → Fin n → ℝ) → ℝ := fun X => (∑ b, ψ h u b X y) / B - M with hZ
  have hZsq : (fun X => Z X ^ 2) = fun X => (∑ b, ∑ c, d b X * d c X) / (B : ℝ) ^ 2 := by
    funext X
    have e : Z X = (∑ b, d b X) / B := by
      simp only [hZ, hd]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hB0.ne']
    rw [e, div_pow, sq (∑ b, d b X), Finset.sum_mul_sum]
  have hsum : Integrable (fun X => ∑ b, ∑ c, d b X * d c X) (Q T n) :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hdd b c
  have hZ2i : Integrable (fun X => Z X ^ 2) (Q T n) := by
    rw [hZsq]; exact hsum.div_const _
  have hZ2 : ∫ X, Z X ^ 2 ∂Q T n ≤ M / B := by
    rw [hZsq, integral_div, integral_finsetSum _
      (fun b _ => integrable_finsetSum _ fun c _ => hdd b c)]
    simp only [integral_finsetSum _ (fun c _ => hdd _ c)]
    have := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hrow b)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    rw [sq, ← mul_assoc, div_mul_cancel₀ M hB0.ne', mul_comm]
  have hZm : Measurable Z := by
    have : ∀ b, Measurable (fun X => ψ h u b X y) := fun b => measurable_ψ_X h u b y
    exact ((Finset.measurable_sum _ fun b _ => this b).div_const _).sub_const _
  have hZi : Integrable (fun X => |Z X|) (Q T n) := by
    have : Integrable Z (Q T n) :=
      ((integrable_finsetSum _ fun b _ => ψ_integrable_X h u b y).div_const _).sub
        (integrable_const _)
    exact this.abs
  set a := ∫ X, |Z X| ∂Q T n with ha
  have hcs : a ^ 2 ≤ ∫ X, Z X ^ 2 ∂Q T n := by
    have h2 : 0 ≤ ∫ X, (|Z X| - a) ^ 2 ∂Q T n := integral_nonneg fun x => sq_nonneg _
    have e : (fun X => (|Z X| - a) ^ 2) = fun X => Z X ^ 2 - 2 * a * |Z X| + a ^ 2 := by
      funext X
      rw [← sq_abs (Z X)]
      ring
    have i1 : Integrable (fun X => Z X ^ 2 - 2 * a * |Z X|) (Q T n) :=
      hZ2i.sub (hZi.const_mul _)
    rw [e, integral_add i1 (integrable_const _), integral_sub hZ2i (hZi.const_mul _),
      integral_const_mul, ← ha, integral_const, probReal_univ, one_smul] at h2
    nlinarith
  have hfin : a ≤ Real.sqrt (M / B) := Real.le_sqrt_of_sq_le (hcs.trans hZ2)
  refine hfin.trans (le_of_eq ?_)
  rw [Real.sqrt_div hM0, hM]
  unfold μf
  congr 1
  have e : ∏ t, f u (y t) = (∏ t, Real.sqrt (f u (y t))) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun t _ => (Real.sq_sqrt (f_nonneg _ _)).symm
  rw [e, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)]

/-! ### Comparison of the acceptance probabilities -/

lemma ψ_integrable (b : Fin B) :
    Integrable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) => ψ h u b q.1 q.2)
      ((Q T n).prod volume) := by
  have hy : ∀ X : Fin T → Fin n → ℝ, Integrable (fun y => ψ h u b X y) ∧
      ∫ y, ψ h u b X y = 1 := by
    intro X
    have hi : ∀ s : ℝ, Integrable (fun x => p (x - s)) ∧ ∫ x, p (x - s) = 1 := by
      intro s
      simp only [p_shift]
      exact ⟨integrable_gaussianPDFReal _ _, integral_gaussianPDFReal_eq_one _ one_ne_zero⟩
    unfold ψ
    refine ⟨Integrable.fintype_prod (f := fun t x => p (x - ∑ j, u j * X t (blk h b j)))
      (fun t => (hi _).1), ?_⟩
    rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
      (f := fun t x => p (x - ∑ j, u j * X t (blk h b j)))]
    exact Finset.prod_eq_one fun t _ => (hi _).2
  rw [integrable_prod_iff (measurable_ψ h u b).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun X => (hy X).1, ?_⟩
  have e : (fun X : Fin T → Fin n → ℝ => ∫ y, ‖ψ h u b X y‖) = fun _ => 1 := by
    funext X
    rw [← (hy X).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ‖ψ h u b X y‖ = ψ h u b X y
    rw [Real.norm_eq_abs, abs_of_nonneg (ψ_bounds _ _ _ _ _).1]
  rw [e]
  exact integrable_const _

lemma μf_integrable : Integrable (μf (T := T) u) :=
  Integrable.fintype_prod (f := fun _ x => f u x) (fun _ => (f_prob u).1)

lemma Aμ_integrable (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) (F : (Fin T → Fin n → ℝ) × (Fin T → ℝ) → ℝ)
    (hF : Integrable F ((Q T n).prod volume)) :
    Integrable (fun q => Afun test q.1 q.2 * F q) ((Q T n).prod volume) := by
  refine hF.bdd_mul (c := 1) (measurable_Afun test).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Afun_bounds _ _ _).1]
  exact (Afun_bounds _ _ _).2

noncomputable def Ival (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) : ℝ :=
  ∫ q, Afun test q.1 q.2 * μf u q.2 ∂(Q T n).prod volume

noncomputable def Jval (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) (b : Fin B) : ℝ :=
  ∫ q, Afun test q.1 q.2 * ψ h u b q.1 q.2 ∂(Q T n).prod volume

lemma mix_gap (hB : 0 < B) (hu : Spread u) (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) :
    |(∑ b, Jval h u test b) / B - Ival (n := n) u test| ≤ Ksqrt ^ T / Real.sqrt B := by
  set P : (Fin T → Fin n → ℝ) × (Fin T → ℝ) → ℝ :=
    fun q => (∑ b, ψ h u b q.1 q.2) / B with hP
  have hPi : Integrable P ((Q T n).prod volume) :=
    (integrable_finsetSum _ fun b _ => ψ_integrable h u b).div_const _
  have hMi : Integrable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) => μf u q.2)
      ((Q T n).prod volume) := (μf_integrable u).comp_snd (Q T n)
  have hDi : Integrable (fun q => |P q - μf u q.2|) ((Q T n).prod volume) := (hPi.sub hMi).abs
  have h1 : (∑ b, Jval h u test b) / B = ∫ q, Afun test q.1 q.2 * P q ∂(Q T n).prod volume := by
    unfold Jval
    rw [← integral_finsetSum _ (fun b _ => Aμ_integrable test _ (ψ_integrable h u b)),
      ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hP]
    rw [← Finset.mul_sum, mul_div_assoc]
  have i1 := Aμ_integrable test P hPi
  have i2 := Aμ_integrable test _ hMi
  rw [h1]
  unfold Ival
  rw [← integral_sub i1 i2]
  have h2 : |∫ q, (Afun test q.1 q.2 * P q - Afun test q.1 q.2 * μf u q.2) ∂(Q T n).prod volume|
      ≤ ∫ q, |P q - μf u q.2| ∂(Q T n).prod volume := by
    refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs hDi fun q => ?_)
    show |Afun test q.1 q.2 * P q - Afun test q.1 q.2 * μf u q.2| ≤ |P q - μf u q.2|
    rw [← mul_sub, abs_mul, abs_of_nonneg (Afun_bounds _ _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (Afun_bounds _ _ _).2
  refine h2.trans ?_
  rw [integral_prod_symm _ hDi]
  have hs := sqrt_f u hu
  have hSi : Integrable (fun y : Fin T → ℝ => ∏ t, Real.sqrt (f u (y t))) :=
    Integrable.fintype_prod (f := fun _ x => Real.sqrt (f u x)) (fun _ => hs.1)
  have h3 := integral_mono hDi.integral_prod_right (hSi.div_const (Real.sqrt B))
    (fun y => mixture_l1 h u hB y)
  refine h3.trans ?_
  rw [integral_div, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (f := fun _ x => Real.sqrt (f u x)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ (integral_nonneg fun _ => Real.sqrt_nonneg _) hs.2 T

lemma pop_gap (v w : Fin m → ℝ) (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) :
    |Ival (n := n) v test - Ival (n := n) w test| ≤ T * ∫ y, |f v y - f w y| := by
  have hMi : ∀ u : Fin m → ℝ,
      Integrable (fun q : (Fin T → Fin n → ℝ) × (Fin T → ℝ) => μf u q.2)
        ((Q T n).prod volume) := fun u => (μf_integrable u).comp_snd (Q T n)
  have i1 := Aμ_integrable test _ (hMi v)
  have i2 := Aμ_integrable test _ (hMi w)
  unfold Ival
  rw [← integral_sub i1 i2]
  have hD : Integrable (fun y : Fin T → ℝ => |μf v y - μf w y|) volume :=
    ((μf_integrable v).sub (μf_integrable w)).abs
  have h2 : |∫ q, (Afun test q.1 q.2 * μf v q.2 - Afun test q.1 q.2 * μf w q.2)
        ∂(Q T n).prod volume|
      ≤ ∫ q : (Fin T → Fin n → ℝ) × (Fin T → ℝ), |μf v q.2 - μf w q.2|
        ∂(Q T n).prod volume := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono (i1.sub i2).abs (hD.comp_snd (Q T n)) fun q => ?_)
    show |Afun test q.1 q.2 * μf v q.2 - Afun test q.1 q.2 * μf w q.2|
      ≤ |μf v q.2 - μf w q.2|
    rw [← mul_sub, abs_mul, abs_of_nonneg (Afun_bounds _ _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (Afun_bounds _ _ _).2
  refine h2.trans ?_
  rw [integral_fun_snd (fun y => |μf v y - μf w y|), probReal_univ, one_smul]
  exact prod_l1 T (f v) (f w) (f_nonneg v) (f_nonneg w) (f_prob v).1 (f_prob w).1
    (f_prob v).2 (f_prob w).2

/-! ### The embedded targets -/

noncomputable def emb (b : Fin B) : Fin n → ℝ := Function.extend (blk h b) u 0

lemma emb_in (b : Fin B) (j : Fin m) : emb h u b (blk h b j) = u j :=
  (blk_inj h b).extend_apply _ _ _

lemma emb_sum (b : Fin B) (F : Fin n → ℝ → ℝ) (hF : ∀ i, F i 0 = 0) :
    ∑ i, F i (emb h u b i) = ∑ j, F (blk h b j) (u j) := by
  symm
  refine Fintype.sum_of_injective (blk h b) (blk_inj h b) _ _ (fun i hi => ?_) (fun j => ?_)
  · unfold emb
    rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    exact hF i
  · rw [emb_in]

lemma emb_unit (b : Fin B) (hu : ∑ j, u j ^ 2 = 1) : vectorNorm (emb h u b) = 1 := by
  unfold vectorNorm
  rw [emb_sum h u b (fun _ x => x ^ 2) (fun _ => by simp), hu, Real.sqrt_one]

lemma emb_sparse (b : Fin B) (k : ℕ) (j0 : Fin m) (h0 : u j0 = 0) (hm : m = k + 1) :
    IsSparse k (emb h u b) := by
  unfold IsSparse
  have hsub : Finset.univ.filter (fun i => emb h u b i ≠ 0)
      ⊆ (Finset.univ.erase j0).image (blk h b) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hne := hi.2
    by_cases hx : ∃ j, blk h b j = i
    · obtain ⟨j, rfl⟩ := hx
      refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
      rintro rfl
      exact hne (by rw [emb_in, h0])
    · exact absurd (by unfold emb; rw [Function.extend_apply' _ _ _ hx]; rfl) hne
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

lemma emb_far (b : Fin B) (k : ℕ) (hm : m = k + 1) (hu : ∑ j, u j ^ 2 = 1) (c : ℝ)
    (_hc : 0 ≤ c) (hfar : ∀ j, c < |u j|) (ε : ℝ) (hε : ε ≤ c) :
    ε < sparseDistance k (emb h u b) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => |u j|)
    Finset.univ_nonempty
  refine lt_of_le_of_lt hε (lt_of_lt_of_le (hfar j0) ?_)
  unfold sparseDistance
  refine le_csInf ⟨_, 0, by simp [IsSparse], rfl⟩ ?_
  rintro d ⟨a, ha, rfl⟩
  rw [emb_unit h u b hu, div_one]
  have : ∃ j, a (blk h b j) = 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.image (blk h b) ⊆ Finset.univ.filter (fun i => a i ≠ 0) := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon j⟩
    have := (Finset.card_le_card hsub).trans ha
    rw [Finset.card_image_of_injective _ (blk_inj h b), Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨j, hj⟩ := this
  refine (hj0 j (Finset.mem_univ _)).trans ?_
  unfold vectorNorm
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := Finset.single_le_sum (f := fun i => (emb h u b - a) i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (blk h b j))
  rwa [Pi.sub_apply, emb_in, hj, sub_zero, ← sq_abs] at h2

lemma acceptance_emb (test : StatisticalTest ((Fin n → ℝ) × ℝ) T) (b : Fin B) :
    acceptance test (vectorObservationLaw (emb h u b)) = Jval h u test b := by
  unfold Jval
  rw [acceptance_eq, integral_prod _ (Aμ_integrable test _ (ψ_integrable h u b))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ψ]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  have e : ∑ i, emb h u b i * X t i = ∑ j, u j * X t (blk h b j) :=
    emb_sum h u b (fun i x => x * X t i) (fun _ => zero_mul _)
  rw [e]

end MatrixSenseRank.Testing.Supplement.Dev.T15

namespace MatrixSenseRank.Testing.Supplement

theorem chk_theorem_15 :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (N : ℕ → ℕ), 4 ≤ k₀ ∧
      ∀ k n : ℕ, k₀ ≤ k → max (k + 1) (N k) ≤ n →
        ∀ ε : ℝ, 0 < ε → ε ≤ accuracyScale k →
          ∀ (T : ℕ) (test : StatisticalTest ((Fin n → ℝ) × ℝ) T),
            VectorGuarantee test k ε → (2 : ℝ) ^ (c * k) ≤ T := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp Dev.LB15.l1Bound_small
  set Tm : ℕ → ℕ := fun k => ⌈Real.exp (k / 64)⌉₊ with hTm
  set Bm : ℕ → ℕ := fun k => ⌈(100 * Dev.LB15.Ksqrt ^ Tm k) ^ 2⌉₊ with hBm
  refine ⟨1 / (64 * Real.log 2), by positivity, max 4 k1, fun k => (k + 1) * Bm k,
    le_max_left _ _, ?_⟩
  intro k n hk hn ε _ hε T test hG
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hkk : k1 ≤ k := le_trans (le_max_right _ _) hk
  have e2 : (2 : ℝ) ^ (1 / (64 * Real.log 2) * (k : ℝ)) = Real.exp (k / 64) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    field_simp
  rw [e2]
  by_contra hlt
  push Not at hlt
  set m := k + 1 with hm
  set B := n / m with hB
  have hBn : B * m ≤ n := Nat.div_mul_le_self n m
  have hm0 : 0 < m := by omega
  have hBm' : Bm k ≤ B := by
    rw [hB, Nat.le_div_iff_mul_le hm0, mul_comm]
    exact le_trans (le_max_right _ _) hn
  have hK := Dev.LB15.one_le_Ksqrt
  have hK0 : (0 : ℝ) < Dev.LB15.Ksqrt := lt_of_lt_of_le one_pos hK
  have hBm0 : 0 < Bm k := by
    rw [hBm]
    exact Nat.ceil_pos.mpr (pow_pos (mul_pos (by norm_num) (pow_pos hK0 _)) 2)
  have hB0 : 0 < B := lt_of_lt_of_le hBm0 hBm'
  -- the two targets
  set v := Dev.LB15.vec m (Real.pi / 2) with hv
  obtain ⟨θ, hθ⟩ := Dev.LB15.vec_far m (by omega)
  set w := Dev.LB15.vec m θ with hw
  have hvu : ∑ j, v j ^ 2 = 1 := Dev.LB15.vec_unit m (by omega) _
  have hwu : ∑ j, w j ^ 2 = 1 := Dev.LB15.vec_unit m (by omega) _
  have hsq : ∀ φ : ℝ, ∀ j, Dev.LB15.vec m φ j ^ 2 ≤ 1 / 2 ∧
      Dev.LB15.vec m φ j ^ 2 * k ≤ 2 := by
    intro φ j
    have h1 := Dev.LB15.vec_sq_le m φ j
    have h4 : (4 : ℝ) ≤ m := by
      have : 4 ≤ m := by omega
      exact_mod_cast this
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    refine ⟨h1.trans ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      linarith
    · refine (mul_le_mul h1 hkm (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
  have hvs : Dev.LB15.Spread v := ⟨hvu, fun j => (hsq _ j).1⟩
  have hws : Dev.LB15.Spread w := ⟨hwu, fun j => (hsq _ j).1⟩
  have hl1 := Dev.LB15.f_l1 k v w hvs hws (fun j => (hsq _ j).2) (fun j => (hsq _ j).2)
    (fun s hs => Dev.LB15.vec_power m s (by omega) _ _)
  -- acceptance bounds
  have hy : ∀ b : Fin B, (9 : ℝ) / 10 ≤ Dev.T15.Jval hBn v test b := by
    intro b
    rw [← Dev.T15.acceptance_emb]
    refine (hG _ (Dev.T15.emb_unit hBn v b hvu)).1 ?_
    exact Dev.T15.emb_sparse hBn v b k ⟨0, hm0⟩ (Dev.LB15.vec_zero m hm0) hm
  have hn' : ∀ b : Fin B, Dev.T15.Jval hBn w test b ≤ (1 : ℝ) / 10 := by
    intro b
    rw [← Dev.T15.acceptance_emb]
    refine (hG _ (Dev.T15.emb_unit hBn w b hwu)).2 ?_
    have hsc := Dev.LB15.scale_lt k hk4
    rw [← hm] at hsc
    refine Dev.T15.emb_far hBn w b k hm hwu _ ?_ hθ ε (hε.trans hsc.le)
    positivity
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have av : (9 : ℝ) / 10 ≤ (∑ b, Dev.T15.Jval hBn v test b) / B := by
    rw [le_div_iff₀ hBr]
    have := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hy b)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at this
    exact this
  have aw : (∑ b, Dev.T15.Jval hBn w test b) / B ≤ (1 : ℝ) / 10 := by
    rw [div_le_iff₀ hBr]
    have := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hn' b)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at this
    exact this
  have g1 := Dev.T15.mix_gap hBn v hB0 hvs test
  have g2 := Dev.T15.mix_gap hBn w hB0 hws test
  have g3 := Dev.T15.pop_gap (n := n) v w test
  -- the mixture error
  have hTT : T ≤ Tm k := by
    have : (T : ℝ) ≤ (Tm k : ℝ) := hlt.le.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hmix : Dev.LB15.Ksqrt ^ T / Real.sqrt B ≤ 1 / 100 := by
    have h1 : 100 * Dev.LB15.Ksqrt ^ Tm k ≤ Real.sqrt B := by
      refine Real.le_sqrt_of_sq_le ?_
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hBm'
    have h2 : Dev.LB15.Ksqrt ^ T ≤ Dev.LB15.Ksqrt ^ Tm k := pow_le_pow_right₀ hK hTT
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hBr)]
    linarith
  have hpop : (T : ℝ) * ∫ y, |Dev.LB15.f v y - Dev.LB15.f w y| ≤ 1 / 100 := by
    refine le_trans ?_ (hk1 k hkk)
    exact mul_le_mul hlt.le hl1 (integral_nonneg fun _ => abs_nonneg _) (Real.exp_pos _).le
  have a := abs_le.mp (g1.trans hmix)
  have b := abs_le.mp (g2.trans hmix)
  have c := abs_le.mp (g3.trans hpop)
  linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end MatrixSenseRank.Testing.Supplement

end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_theorem_15 := @MatrixSenseRank.Testing.Supplement.chk_theorem_15
