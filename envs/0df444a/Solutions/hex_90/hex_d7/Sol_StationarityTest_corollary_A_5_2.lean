-- Prove2me | solution 2 for StationarityTest.corollary_A_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:24.647492+00:00
-- url     : https://prove2.me/submissions/5e8311ff-22ef-4094-b7ea-e8fec3479fbd

import Definitions.hex_d3.hex_95.Def_StationarityTest_Geometry
import Definitions.hex_fb.hex_88.Def_StationarityTest_Lindbladian

set_option autoImplicit false

section SinhPart

open MeasureTheory Set Filter Topology

namespace W54

/-- coth partial fractions: for real `y ≠ 0`,
`Σ_{n≥0} 2y/(y²+(n+1)²) = π coth(πy) - 1/y`. -/
lemma hasSum_coth (y : ℝ) (hy : y ≠ 0) :
    HasSum (fun n : ℕ => 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2))
      (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) := by
  have hx : (Complex.I * y) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    simp at this
    exact hy this.symm
  have key : HasSum (fun n => cotTerm (Complex.I * y) n)
      (Real.pi * Complex.cot (Real.pi * (Complex.I * y)) - 1 / (Complex.I * y)) := by
    rw [cot_series_rep' hx]
    exact (summable_cotTerm hx).hasSum
  have key2 := key.mul_left Complex.I
  have hsh : Real.sinh (Real.pi * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    exact mul_ne_zero Real.pi_ne_zero hy
  have hshC : Complex.sinh ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact_mod_cast hsh
  have e_terms : ∀ n : ℕ, Complex.I * cotTerm (Complex.I * y) n =
      ((2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    simp only [cotTerm]
    have h1 : (Complex.I * y - ((n : ℂ) + 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hy this
    have h2 : (Complex.I * y + ((n : ℂ) + 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hy this
    have h3 : ((y : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < y ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have e_sum : Complex.I * (Real.pi * Complex.cot (Real.pi * (Complex.I * y)) - 1 / (Complex.I * y))
      = ((Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y : ℝ) : ℂ) := by
    have e1 : (Real.pi : ℂ) * (Complex.I * y) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    rw [← Complex.ofReal_sinh] at hshC
    have hshC' : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := hshC
    push_cast
    field_simp
  rw [← Complex.hasSum_ofReal, ← e_sum]
  exact key2.congr_fun (fun n => (e_terms n).symm)

/-- `tanh u = 2 coth (2u) - coth u` for `u ≠ 0`. -/
lemma tanh_eq_two_coth (u : ℝ) (hu : u ≠ 0) :
    Real.tanh u = 2 * (Real.cosh (2 * u) / Real.sinh (2 * u)) - Real.cosh u / Real.sinh u := by
  have hs : Real.sinh u ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact hu
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul, Real.sinh_two_mul]
  field_simp
  ring

/-- tanh partial fractions: `Σ_{k≥0} 4y/(y²+(2k+1)²) = π tanh(πy/2)`. -/
lemma hasSum_tanh (y : ℝ) :
    HasSum (fun k : ℕ => 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2))
      (Real.pi * Real.tanh (Real.pi * y / 2)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [mul_zero, zero_div, Real.tanh_zero]
    exact hasSum_zero
  have hy2 : y / 2 ≠ 0 := div_ne_zero hy two_ne_zero
  -- the full series `f n = 4y/(y²+(n+1)²)`
  have hf := (hasSum_coth y hy).mul_left 2
  have hodd := hasSum_coth (y / 2) hy2
  have hs : Summable (fun k : ℕ => 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := by
    have := hf.summable.comp_injective (i := fun k : ℕ => 2 * k)
      (fun a b h => by simpa using h)
    refine this.congr (fun k => ?_)
    simp only [Function.comp]
    push_cast
    field_simp
    ring
  have hev := hs.hasSum
  have hall := HasSum.even_add_odd (f := fun n : ℕ => 2 * (2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2)))
    (m := ∑' k : ℕ, 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2))
    (m' := Real.pi * (Real.cosh (Real.pi * (y / 2)) / Real.sinh (Real.pi * (y / 2))) - 1 / (y / 2))
    (by
      refine hev.congr_fun (fun k => ?_)
      push_cast
      field_simp
      ring)
    (by
      refine hodd.congr_fun (fun k => ?_)
      push_cast
      field_simp
      ring)
  have huniq := hf.unique hall
  rw [hs.hasSum_iff]
  have e : Real.pi * Real.tanh (Real.pi * y / 2) =
      2 * (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) -
      (Real.pi * (Real.cosh (Real.pi * (y / 2)) / Real.sinh (Real.pi * (y / 2))) - 1 / (y / 2)) := by
    rw [tanh_eq_two_coth (Real.pi * y / 2) (by positivity)]
    have : 2 * (Real.pi * y / 2) = Real.pi * y := by ring
    rw [this]
    have : Real.pi * (y / 2) = Real.pi * y / 2 := by ring
    rw [this]
    field_simp
    ring
  rw [e, huniq]
  ring

/-- `∫_{t>0} sin(νt) e^{-λt} dt = ν/(ν²+λ²)` -/
lemma sin_mul_exp_Ioi (ν l : ℝ) (hl : 0 < l) :
    IntegrableOn (fun t : ℝ => Real.sin (ν * t) * Real.exp (-(l * t))) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.sin (ν * t) * Real.exp (-(l * t)) = ν / (ν ^ 2 + l ^ 2) := by
  set a : ℂ := -(l : ℂ) + ν * Complex.I with ha
  have hre : a.re < 0 := by simp [ha, hl]
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hval := integral_exp_mul_complex_Ioi hre 0
  have hpt : ∀ t : ℝ, Real.sin (ν * t) * Real.exp (-(l * t)) =
      RCLike.im (Complex.exp (a * t)) := by
    intro t
    rw [RCLike.im_to_complex, Complex.exp_im]
    simp only [ha, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.mul_im, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.neg_im]
    ring_nf
  constructor
  · have h2 : IntegrableOn (fun x : ℝ => RCLike.im (Complex.exp (a * x))) (Ioi 0) := hint.im
    exact h2.congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi
  · simp_rw [hpt]
    rw [integral_im hint, hval, RCLike.im_to_complex]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hden : (l : ℂ) ^ 2 + (ν : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < l ^ 2 + ν ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hdiv : -1 / a = ((l / (l ^ 2 + ν ^ 2) : ℝ) : ℂ) +
        ((ν / (l ^ 2 + ν ^ 2) : ℝ) : ℂ) * Complex.I := by
      have ha0 : a ≠ 0 := by
        intro h; rw [h] at hre; simp at hre
      rw [div_eq_iff ha0, ha]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdiv]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re]
    ring

/-- the geometric series `1/(β sinh x) = Σ_k (2/β) e^{-(2k+1)x}` for `x > 0`. -/
lemma hasSum_inv_sinh (β x : ℝ) (hβ : 0 < β) (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 / β * Real.exp (-((2 * (k : ℝ) + 1) * x)))
      (1 / (β * Real.sinh x)) := by
  set u := Real.exp (-x) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := by rw [hu, Real.exp_lt_one_iff]; linarith
  have hg := hasSum_geometric_of_lt_one (r := u ^ 2) (by positivity)
    (by nlinarith)
  have hg2 := hg.mul_left (2 / β * u)
  have hterm : ∀ k : ℕ, 2 / β * u * (u ^ 2) ^ k = 2 / β * Real.exp (-((2 * (k : ℝ) + 1) * x)) := by
    intro k
    rw [hu, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hsum : 2 / β * u * (1 - u ^ 2)⁻¹ = 1 / (β * Real.sinh x) := by
    have hex : Real.exp x = u⁻¹ := by rw [hu, Real.exp_neg, inv_inv]
    rw [Real.sinh_eq, hex, ← hu]
    have h1 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h2 : u⁻¹ - u ≠ 0 := by
      have : u < u⁻¹ := by
        rw [lt_inv_comm₀ hu0 hu0]
        calc u⁻¹ > 1 := by rw [gt_iff_lt, one_lt_inv₀ hu0]; exact hu1
          _ > u := hu1
      linarith
    field_simp
  rw [← hsum]
  exact hg2.congr_fun (fun k => (hterm k).symm)

/-- `sinh(x) ≥ (x/2) e^{x/2}` for `x ≥ 0`. -/
lemma sinh_ge (x : ℝ) (hx : 0 ≤ x) : x / 2 * Real.exp (x / 2) ≤ Real.sinh x := by
  have h2 := Real.sinh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  rw [h2]
  have hs : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hc : Real.exp (x / 2) / 2 ≤ Real.cosh (x / 2) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(x / 2))
    linarith
  have he := Real.exp_pos (x / 2)
  nlinarith

/-- the integrand of the coherent term is dominated by an exponential. -/
lemma kernel_bound (β ν t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    ‖Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β)))‖ ≤
      |ν| / Real.pi * Real.exp (-(Real.pi / β) * t) := by
  set x := 2 * Real.pi * t / β with hxdef
  have hx : 0 < x := by positivity
  have hsh := sinh_ge x hx.le
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hsin : |Real.sin (ν * t)| ≤ |ν| * t := by
    have := Real.abs_sin_le_abs (x := ν * t)
    rwa [abs_mul, abs_of_pos ht] at this
  have hexp : Real.exp (-(Real.pi / β) * t) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hxdef]; field_simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (β * Real.sinh x)), hexp]
  have hpi := Real.pi_pos
  have hE := Real.exp_pos (x / 2)
  rw [mul_one_div, div_le_iff₀ (by positivity : 0 < β * Real.sinh x)]
  calc |Real.sin (ν * t)| ≤ |ν| * t := hsin
    _ = |ν| / Real.pi * (Real.exp (x / 2))⁻¹ * (β * (x / 2 * Real.exp (x / 2))) := by
        rw [hxdef]; field_simp
    _ ≤ |ν| / Real.pi * (Real.exp (x / 2))⁻¹ * (β * Real.sinh x) := by
        gcongr

/-- the coherent-term integrand is integrable on `(0, ∞)`. -/
lemma kernel_integrable (β ν : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))))
      (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => |ν| / Real.pi * Real.exp (-(Real.pi / β) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by have := Real.pi_pos; simp only [neg_lt_zero]; positivity) 0).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    exact kernel_bound β ν t hβ ht

/-- the `k`-th term of the series expansion of the coherent-term integrand. -/
noncomputable def Fk (β ν : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (ν * t) * (2 / β * Real.exp (-((2 * (k : ℝ) + 1) * (2 * Real.pi * t / β))))

/-- `λ_k = (2k+1) 2π/β`. -/
noncomputable def lamk (β : ℝ) (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * (2 * Real.pi / β)

lemma lamk_pos (β : ℝ) (hβ : 0 < β) (k : ℕ) : 0 < lamk β k := by
  unfold lamk; have := Real.pi_pos; positivity

lemma Fk_eq (β ν : ℝ) (hβ : 0 < β) (k : ℕ) (t : ℝ) :
    Fk β ν k t = 2 / β * (Real.sin (ν * t) * Real.exp (-(lamk β k * t))) := by
  unfold Fk lamk
  have : (2 * (k : ℝ) + 1) * (2 * Real.pi * t / β) = (2 * (k : ℝ) + 1) * (2 * Real.pi / β) * t := by
    field_simp
  rw [this]; ring

lemma Fk_integrable (β ν : ℝ) (hβ : 0 < β) (k : ℕ) : IntegrableOn (Fk β ν k) (Ioi 0) := by
  have : IntegrableOn (fun t : ℝ => 2 / β * (Real.sin (ν * t) * Real.exp (-(lamk β k * t))))
      (Ioi 0) := ((sin_mul_exp_Ioi ν (lamk β k) (lamk_pos β hβ k)).1).const_mul (2 / β)
  refine this.congr_fun (fun t _ => (Fk_eq β ν hβ k t).symm) measurableSet_Ioi

lemma Fk_integral (β ν : ℝ) (hβ : 0 < β) (k : ℕ) :
    ∫ t in Ioi 0, Fk β ν k t = 2 / β * (ν / (ν ^ 2 + lamk β k ^ 2)) := by
  simp_rw [Fk_eq β ν hβ k]
  rw [integral_const_mul, (sin_mul_exp_Ioi ν (lamk β k) (lamk_pos β hβ k)).2]

lemma Fk_norm_integral_le (β ν : ℝ) (hβ : 0 < β) (k : ℕ) :
    ∫ t in Ioi 0, ‖Fk β ν k t‖ ≤ 8 * |ν| / (β * lamk β k ^ 2) := by
  set l := lamk β k with hl
  have hl0 : 0 < l := lamk_pos β hβ k
  have hgi : IntegrableOn (fun t : ℝ => 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hval : ∫ t in Ioi 0, 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t) =
      8 * |ν| / (β * l ^ 2) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  rw [← hval]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hgi ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : 0 < t := ht
  show ‖Fk β ν k t‖ ≤ 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t)
  rw [Fk_eq β ν hβ k, ← hl, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < 2 / β)]
  have hsin : |Real.sin (ν * t)| ≤ |ν| * t := by
    have := Real.abs_sin_le_abs (x := ν * t)
    rwa [abs_mul, abs_of_pos ht'] at this
  have hte : t * Real.exp (-(l * t)) ≤ 2 / l * Real.exp (-(l / 2) * t) := by
    have hE := Real.exp_pos (l / 2 * t)
    have hA : t * Real.exp (-(l / 2) * t) ≤ 2 / l := by
      have h1 : l / 2 * t ≤ Real.exp (l / 2 * t) := by
        have := Real.add_one_le_exp (l / 2 * t); linarith
      have e : Real.exp (-(l / 2) * t) = (Real.exp (l / 2 * t))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [e, ← div_eq_mul_inv, div_le_iff₀ hE]
      calc t = 2 / l * (l / 2 * t) := by field_simp
        _ ≤ 2 / l * Real.exp (l / 2 * t) := by gcongr
    have e2 : Real.exp (-(l * t)) = Real.exp (-(l / 2) * t) * Real.exp (-(l / 2) * t) := by
      rw [← Real.exp_add]; ring_nf
    have hE3 := Real.exp_pos (-(l / 2) * t)
    calc t * Real.exp (-(l * t)) = (t * Real.exp (-(l / 2) * t)) * Real.exp (-(l / 2) * t) := by
          rw [e2]; ring
      _ ≤ 2 / l * Real.exp (-(l / 2) * t) := by gcongr
  have hE := Real.exp_pos (-(l * t))
  calc 2 / β * (|Real.sin (ν * t)| * Real.exp (-(l * t)))
      ≤ 2 / β * (|ν| * t * Real.exp (-(l * t))) := by gcongr
    _ = 2 / β * |ν| * (t * Real.exp (-(l * t))) := by ring
    _ ≤ 2 / β * |ν| * (2 / l * Real.exp (-(l / 2) * t)) := by gcongr
    _ = 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t) := by ring

lemma Fk_summable (β ν : ℝ) (hβ : 0 < β) :
    Summable (fun k : ℕ => ∫ t in Ioi 0, ‖Fk β ν k t‖) := by
  have hpi := Real.pi_pos
  set C := 8 * |ν| / (β * (2 * Real.pi / β) ^ 2) with hC
  have hsum : Summable (fun k : ℕ => C * (1 / ((k : ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left C ?_
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    have h2 := (summable_nat_add_iff 1).mpr this
    refine h2.congr (fun k => ?_)
    push_cast; ring
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
    (fun k => ?_) hsum
  refine (Fk_norm_integral_le β ν hβ k).trans ?_
  rw [hC]
  unfold lamk
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : 0 < 2 * Real.pi / β := by positivity
  rw [mul_pow, div_mul_div_comm, mul_one]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  calc β * (2 * Real.pi / β) ^ 2 * ((k : ℝ) + 1) ^ 2
      ≤ β * (2 * Real.pi / β) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by gcongr
    _ = β * ((2 * (k : ℝ) + 1) ^ 2 * (2 * Real.pi / β) ^ 2) := by ring

/-- **The principal-value kernel integral**:
`∫_0^∞ sin(νt)/(β sinh(2πt/β)) dt = tanh(βν/4)/4`. -/
theorem sinh_integral (β ν : ℝ) (hβ : 0 < β) :
    ∫ t in Ioi 0, Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) =
      Real.tanh (β * ν / 4) / 4 := by
  have hpi := Real.pi_pos
  have hpt : EqOn (fun t : ℝ => Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))))
      (fun t => ∑' k : ℕ, Fk β ν k t) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hx : 0 < 2 * Real.pi * t / β := by positivity
    exact (((hasSum_inv_sinh β _ hβ hx).mul_left (Real.sin (ν * t))).tsum_eq).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [← integral_tsum_of_summable_integral_norm (fun k => Fk_integrable β ν hβ k)
    (Fk_summable β ν hβ)]
  simp_rw [Fk_integral β ν hβ]
  have hT := (hasSum_tanh (β * ν / (2 * Real.pi))).mul_left (1 / (4 * Real.pi))
  have hH : HasSum (fun k : ℕ => 2 / β * (ν / (ν ^ 2 + lamk β k ^ 2)))
      (Real.tanh (β * ν / 4) / 4) := by
    have e1 : Real.pi * (β * ν / (2 * Real.pi)) / 2 = β * ν / 4 := by field_simp; ring
    rw [e1] at hT
    have e2 : 1 / (4 * Real.pi) * (Real.pi * Real.tanh (β * ν / 4)) = Real.tanh (β * ν / 4) / 4 := by
      field_simp
    rw [e2] at hT
    refine hT.congr_fun (fun k => ?_)
    unfold lamk
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : ν ^ 2 + ((2 * (k : ℝ) + 1) * (2 * Real.pi / β)) ^ 2 ≠ 0 := by positivity
    have h2 : (β * ν / (2 * Real.pi)) ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  exact hH.tsum_eq

/-- complex form used for the coherent term:
`∫_0^∞ c(t) (e^{itν} - e^{-itν}) dt = (i/2) tanh(βν/4)`, `c(t) = 1/(β sinh(2πt/β))`. -/
theorem coh_kernel_integral (β ν : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Ioi 0) ∧
    ∫ t in Ioi 0, ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
      Complex.I / 2 * (Real.tanh (β * ν / 4) : ℂ) := by
  have hpt : ∀ t : ℝ, ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
      (2 * Complex.I) * ((Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) : ℝ) : ℂ) := by
    intro t
    have e : Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)) =
        2 * Complex.I * Complex.sin ((ν * t : ℝ) : ℂ) := by
      rw [Complex.sin]
      push_cast
      have h1 : Complex.I * (t : ℂ) * ν = (ν : ℂ) * t * Complex.I := by ring
      rw [h1, neg_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, ← Complex.ofReal_sin]
    push_cast
    ring
  have hint := kernel_integrable β ν hβ
  constructor
  · have : IntegrableOn (fun t : ℝ => (2 * Complex.I) *
        ((Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) : ℝ) : ℂ)) (Ioi 0) :=
      (hint.ofReal).const_mul _
    exact this.congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi
  · simp_rw [hpt]
    rw [integral_const_mul, integral_complex_ofReal, sinh_integral β ν hβ]
    push_cast
    ring

end W54

end SinhPart

section SpecPart

open Matrix MeasureTheory

namespace W54
open StationarityTest

variable {n q : ℕ}

/-- entrywise integrability of an operator-valued function -/
def EntInt (F : ℝ → Op n q) : Prop := ∀ a b, Integrable (fun t => F t a b)

/-- entrywise integrability on a set -/
def EntIntOn (S : Set ℝ) (F : ℝ → Op n q) : Prop := ∀ a b, IntegrableOn (fun t => F t a b) S

lemma matInt_conj (P Q : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    matInt (fun t => P * F t * Q) = P * matInt F * Q := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_mul_const, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul]
    · intro a _; exact (hF a b).const_mul _
  · intro b _
    exact (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _

lemma matIntOn_conj (S : Set ℝ) (P Q : Op n q) (F : ℝ → Op n q) (hF : EntIntOn S F) :
    matIntOn S (fun t => P * F t * Q) = P * matIntOn S F * Q := by
  ext y z
  simp only [matIntOn, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_mul_const, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul]
    · intro a _; exact (hF a b).const_mul _
  · intro b _
    exact (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _

lemma entInt_conj (P Q : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    EntInt (fun t => P * F t * Q) := by
  intro y z
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ (fun b _ =>
    (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _)

lemma matInt_smul (c : ℂ) (F : ℝ → Op n q) : matInt (fun t => c • F t) = c • matInt F := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul]

lemma matInt_add (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    matInt (fun t => F t + G t) = matInt F + matInt G := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.add_apply]
  rw [integral_add (hF y z) (hG y z)]

lemma matInt_sub (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    matInt (fun t => F t - G t) = matInt F - matInt G := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.sub_apply]
  rw [integral_sub (hF y z) (hG y z)]

lemma matInt_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → Op n q) (hF : ∀ i ∈ s, EntInt (F i)) :
    matInt (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, matInt (F i) := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.sum_apply]
  rw [integral_finsetSum]
  intro i hi; exact hF i hi y z

/-- the matrix exponential of a conjugated diagonal matrix -/
lemma exp_conj_diag (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (c : ℂ) :
    NormedSpace.exp (c • (U * diagonal (fun j => (E j : ℂ)) * star U)) =
      U * diagonal (fun j => Complex.exp (c * E j)) * star U := by
  have hunit : IsUnit U := ⟨⟨U, star U, hU', hU⟩, rfl⟩
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU
  have h1 : c • (U * diagonal (fun j => (E j : ℂ)) * star U) =
      U * diagonal (fun j => c * (E j : ℂ)) * U⁻¹ := by
    rw [hinv]
    have : diagonal (fun j => c * (E j : ℂ)) = c • diagonal (fun j => (E j : ℂ)) := by
      ext a b; by_cases h : a = b <;> simp [h]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, Pi.exp_def]
  simp_rw [← Complex.exp_eq_exp_ℂ]

/-- the Heisenberg evolution in the eigenbasis -/
lemma heis_eq (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) (Y : Op n q) :
    heis (U * diagonal (fun j => (E j : ℂ)) * star U) t Y =
      U * (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * Y * U) *
        diagonal (fun j => Complex.exp (-(Complex.I * t) * E j))) * star U := by
  unfold heis
  rw [exp_conj_diag U hU hU' E, exp_conj_diag U hU hU' E]
  simp only [Matrix.mul_assoc]

lemma diag_sandwich_apply (a b : QAlgorithms.Qubits (n * q) → ℂ) (Y : Op n q) (j k) :
    (diagonal a * Y * diagonal b) j k = a j * Y j k * b k := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- the normalization of the Fourier transform of the Gaussian filter -/
noncomputable def gK (σ : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (Real.pi / σ ^ 2)

/-- the Fourier transform `ĝ(x) = K e^{-x²/(4σ²)}` of the Gaussian filter -/
noncomputable def gh (σ x : ℝ) : ℝ := gK σ * Real.exp (-(x ^ 2 / (4 * σ ^ 2)))

lemma oft_scalar (σ x : ℝ) (hσ : 0 < σ) :
    Integrable (fun t : ℝ => Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ)) ∧
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ) = (gh σ x : ℂ) := by
  have hb : (-(σ : ℂ) ^ 2).re < 0 := by
    have : (-(σ : ℂ) ^ 2) = ((-σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]; nlinarith
  have hpt : ∀ t : ℝ, Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ) =
      (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) : ℂ) *
        Complex.exp (-(σ : ℂ) ^ 2 * t ^ 2 + (-(Complex.I * x)) * t + 0) := by
    intro t
    unfold filterF
    push_cast
    rw [show -(σ : ℂ) ^ 2 * (t : ℂ) ^ 2 + (-(Complex.I * x)) * t + 0 =
      (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2)) + (-(Complex.I * x * t)) by ring, Complex.exp_add]
    ring
  constructor
  · have := (integrable_cexp_quadratic' hb (-(Complex.I * x)) 0).const_mul
      (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) : ℂ)
    exact this.congr (Filter.Eventually.of_forall fun t => (hpt t).symm)
  · simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_quadratic hb]
    unfold gh gK
    have hpi := Real.pi_pos
    have e1 : ((Real.pi : ℂ) / -(-(σ : ℂ) ^ 2)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / σ ^ 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      ring_nf
    rw [e1]
    have e2 : (0 : ℂ) - (-(Complex.I * x)) ^ 2 / (4 * -(σ : ℂ) ^ 2) =
        ((-(x ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by
      have hσ2 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e2, ← Complex.ofReal_exp]
    push_cast
    ring

/-- the operator Fourier transform in the eigenbasis: entries `A'_{jk} ĝ(ω - ν_{jk})` -/
noncomputable def Dm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (σ ω : ℝ) : Op n q :=
  Matrix.of fun j k => (star U * A * U) j k * (gh σ (ω - (E j - E k)) : ℂ)

lemma smul_conj (c : ℂ) (U Y V : Op n q) : c • (U * Y * V) = U * (c • Y) * V := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma oft_integrand_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (σ ω t : ℝ) (j k) :
    ((Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
      (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * A * U) *
        diagonal (fun j => Complex.exp (-(Complex.I * t) * E j)))) j k =
    (star U * A * U) j k *
      (Complex.exp (-(Complex.I * ((ω - (E j - E k) : ℝ) : ℂ) * t)) * (filterF σ t : ℂ)) := by
  rw [Matrix.smul_apply, diag_sandwich_apply, smul_eq_mul]
  have : Complex.exp (-(Complex.I * ((ω - (E j - E k) : ℝ) : ℂ) * t)) =
      Complex.exp (-(Complex.I * ω * t)) * Complex.exp (Complex.I * t * E j) *
        Complex.exp (-(Complex.I * t) * E k) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  ring

lemma oft_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω : ℝ) :
    oft (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω = U * Dm U A E σ ω * star U := by
  unfold oft
  have hfun : (fun t : ℝ => (Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
      heis (U * diagonal (fun j => (E j : ℂ)) * star U) t A) = fun t : ℝ =>
      U * ((Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
        (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * A * U) *
          diagonal (fun j => Complex.exp (-(Complex.I * t) * E j)))) * star U := by
    funext t
    rw [heis_eq U hU hU' E]
    exact smul_conj _ U _ (star U)
  rw [hfun, matInt_conj]
  · rw [smul_conj]
    congr 1
    congr 1
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [matInt, Matrix.of_apply, Dm]
    simp_rw [oft_integrand_apply]
    rw [integral_const_mul, mul_left_comm, (oft_scalar σ _ hσ).2]
  · intro j k
    simp_rw [oft_integrand_apply]
    exact (oft_scalar σ _ hσ).1.const_mul _

/-- `I₁(ν₁, ν₂) = ∫ γ(ω) ĝ(ω-ν₁) ĝ(ω-ν₂) dω` -/
noncomputable def I1 (β σ ν1 ν2 : ℝ) : ℝ :=
  ∫ ω, gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)

lemma gammaM_le_one (β σ ω : ℝ) (hβ : 0 ≤ β) : |gammaM β σ ω| ≤ 1 := by
  unfold gammaM
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ max (ω + β * σ ^ 2 / 2) 0 := le_max_right _ _
  nlinarith

lemma gammaM_cont (β σ : ℝ) : Continuous (gammaM β σ) := by
  unfold gammaM; fun_prop

lemma gh_cont (σ : ℝ) : Continuous (gh σ) := by
  unfold gh; fun_prop

lemma gh_abs_le (σ x : ℝ) : |gh σ x| ≤ |gK σ| := by
  unfold gh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-(x ^ 2 / (4 * σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x ^ 2 / (4 * σ ^ 2) := by positivity
    linarith
  have h0 := abs_nonneg (gK σ)
  nlinarith

lemma gh_integrable (σ ν : ℝ) (hσ : 0 < σ) : Integrable (fun ω => gh σ (ω - ν)) := by
  unfold gh
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := (h1.comp_sub_right ν).const_mul (gK σ)
  refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp]
  congr 2
  ring

lemma I1_integrable (β σ ν1 ν2 : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) :
    Integrable (fun ω => gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)) := by
  have h := (gh_integrable σ ν1 hσ).bdd_mul (f := fun ω => gammaM β σ ω * gh σ (ω - ν2))
    (c := |gK σ|)
    (((gammaM_cont β σ).mul ((gh_cont σ).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have := gammaM_le_one β σ ω hβ
      have := gh_abs_le σ (ω - ν2)
      have := abs_nonneg (gammaM β σ ω)
      have := abs_nonneg (gh σ (ω - ν2))
      nlinarith)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

lemma max_neg_eq (u : ℝ) : max (-u) 0 = max u 0 - u := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- detailed balance of the transition weights -/
lemma I1_detailed_balance (β σ ν1 ν2 : ℝ) (hσ : 0 < σ) :
    Real.exp (β * (ν1 + ν2) / 2) * I1 β σ ν1 ν2 = I1 β σ (-ν1) (-ν2) := by
  have hσ2 : σ ≠ 0 := hσ.ne'
  set F : ℝ → ℝ := fun ω => gammaM β σ ω * gh σ (ω + ν1) * gh σ (ω + ν2) with hF
  have h1 : I1 β σ (-ν1) (-ν2) = ∫ ω, F ω := by
    unfold I1; simp only [hF, sub_neg_eq_add]
  have h2 : ∫ ω, F ω = ∫ ω, F (-(β * σ ^ 2) - ω) := (integral_sub_left_eq_self F volume _).symm
  have key : ∀ ω, F (-(β * σ ^ 2) - ω) =
      Real.exp (β * (ν1 + ν2) / 2) * (gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)) := by
    intro ω
    simp only [hF, gammaM, gh]
    have hmax : max (-(β * σ ^ 2) - ω + β * σ ^ 2 / 2) 0 =
        max (ω + β * σ ^ 2 / 2) 0 - (ω + β * σ ^ 2 / 2) := by
      rw [← max_neg_eq]; congr 1; ring
    rw [hmax]
    set M := max (ω + β * σ ^ 2 / 2) 0
    calc Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2)))) *
          (gK σ * Real.exp (-((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2)))) *
          (gK σ * Real.exp (-((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2))))
        = gK σ * gK σ * (Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2)))) *
          Real.exp (-((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2))) *
          Real.exp (-((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2)))) := by ring
      _ = gK σ * gK σ * Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2))) +
          -((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2)) +
          -((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2))) := by
          rw [Real.exp_add, Real.exp_add]
      _ = gK σ * gK σ * Real.exp (β * (ν1 + ν2) / 2 + -(β * M) +
          -((ω - ν1) ^ 2 / (4 * σ ^ 2)) + -((ω - ν2) ^ 2 / (4 * σ ^ 2))) := by
          congr 2
          field_simp
          ring
      _ = Real.exp (β * (ν1 + ν2) / 2) * (Real.exp (-(β * M)) *
          (gK σ * Real.exp (-((ω - ν1) ^ 2 / (4 * σ ^ 2)))) *
          (gK σ * Real.exp (-((ω - ν2) ^ 2 / (4 * σ ^ 2))))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h1, h2]
  simp_rw [key]
  rw [integral_const_mul]
  rfl

/-- `e^{itE}` and `e^{-itE}` as diagonal matrices -/
noncomputable def dgp (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : Op n q :=
  diagonal (fun j => Complex.exp (Complex.I * t * E j))

noncomputable def dgm (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : Op n q :=
  diagonal (fun j => Complex.exp (-(Complex.I * t) * E j))

lemma dgm_mul_dgp (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : dgm E t * dgp E t = 1 := by
  unfold dgm dgp
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j
  rw [← Complex.exp_add]; ring_nf; simp

lemma dgp_ct (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : (dgp E t)ᴴ = dgm E t := by
  unfold dgm dgp
  rw [diagonal_conjTranspose]
  congr 1; funext j
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma dgm_ct (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : (dgm E t)ᴴ = dgp E t := by
  rw [← dgp_ct, conjTranspose_conjTranspose]

lemma unit_cancel (U : Op n q) (hU : star U * U = 1) (W : Op n q) : star U * (U * W) = W := by
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma conj_ct (U Y : Op n q) : (U * Y * star U)ᴴ = U * Yᴴ * star U := by
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma oftT_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω t : ℝ) :
    oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t =
      U * (dgp E t * Dm U A E σ ω * dgm E t) * star U := by
  unfold oftT
  rw [oft_eig U hU hU' E A σ hσ, heis_eq U hU hU' E]
  unfold dgp dgm
  congr 3
  simp only [Matrix.mul_assoc, unit_cancel U hU, hU, Matrix.mul_one]

lemma oftT_sq (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω t : ℝ) :
    (oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t)ᴴ *
      oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t =
      U * dgp E t * ((Dm U A E σ ω)ᴴ * Dm U A E σ ω) * (dgm E t * star U) := by
  rw [oftT_eig U hU hU' E A σ hσ, conj_ct, conjTranspose_mul, conjTranspose_mul, dgp_ct, dgm_ct]
  simp only [Matrix.mul_assoc, unit_cancel U hU]
  congr 2
  rw [← Matrix.mul_assoc (dgm E t) (dgp E t), dgm_mul_dgp, Matrix.one_mul]

/-- `M = ∫ γ(ω) D(ω)† D(ω) dω` in the eigenbasis -/
noncomputable def Mm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) : Op n q :=
  matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))

lemma DmDm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ ω : ℝ) (j k) :
    (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) j k =
      ∑ l, star ((star U * A * U) l j) * (star U * A * U) l k *
        ((gammaM β σ ω * gh σ (ω - (E l - E j)) * gh σ (ω - (E l - E k)) : ℝ) : ℂ) := by
  unfold Dm
  generalize star U * A * U = B
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma entInt_DmDm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) : EntInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) := by
  intro j k
  simp_rw [DmDm_apply]
  exact integrable_finsetSum _ (fun l _ =>
    ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _)

lemma Mm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (j k) :
    Mm U A E β σ j k = ∑ l, star ((star U * A * U) l j) * (star U * A * U) l k *
        (I1 β σ (E l - E j) (E l - E k) : ℂ) := by
  simp only [Mm, matInt, Matrix.of_apply]
  simp_rw [DmDm_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, integral_complex_ofReal]
    rfl
  · intro l _; exact ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _

lemma cohQ_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) (t : ℝ) :
    cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A t =
      U * dgp E t * Mm U A E β σ * (dgm E t * star U) := by
  unfold cohQ
  simp_rw [oftT_sq U hU hU' E A σ hσ, smul_conj]
  rw [matInt_conj _ _ _ (entInt_DmDm U A E β σ hβ hσ)]
  rfl

lemma coh_entry (E : QAlgorithms.Qubits (n * q) → ℝ) (M : Op n q) (c t : ℝ) (j k) :
    (((c : ℝ) : ℂ) • (dgp E t * M * dgm E t - dgp E (-t) * M * dgm E (-t))) j k =
      M j k * (((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * ((E j - E k : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * t * ((E j - E k : ℝ) : ℂ))))) := by
  rw [Matrix.smul_apply, Matrix.sub_apply, dgp, dgm, dgp, dgm, diag_sandwich_apply,
    diag_sandwich_apply, smul_eq_mul]
  have e1 : Complex.exp (Complex.I * t * E j) * Complex.exp (-(Complex.I * t) * E k) =
      Complex.exp (Complex.I * t * ((E j - E k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) *
      Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k) =
      Complex.exp (-(Complex.I * t * ((E j - E k : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc ((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * E j) * M j k *
        Complex.exp (-(Complex.I * t) * E k) -
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) * M j k *
        Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k))
      = M j k * (((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * E j) *
          Complex.exp (-(Complex.I * t) * E k) -
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) *
          Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k))) := by ring
    _ = _ := by rw [e1, e2]

lemma coherent_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (J : ℝ → ℂ)
    (hJ : ∀ ν : ℝ, IntegrableOn (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) = J ν) :
    coherent (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A =
      U * Matrix.of (fun j k => Mm U A E β σ j k * J (E j - E k)) * star U := by
  unfold coherent
  have hfun : (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) •
      (cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A t -
        cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (-t))) =
      fun t : ℝ => U * (((cKernel β t : ℝ) : ℂ) • (dgp E t * Mm U A E β σ * dgm E t -
        dgp E (-t) * Mm U A E β σ * dgm E (-t))) * star U := by
    funext t
    rw [cohQ_eig U hU hU' E A β σ hβ hσ, cohQ_eig U hU hU' E A β σ hβ hσ, ← smul_conj]
    congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  rw [hfun, matIntOn_conj]
  · congr 2
    ext j k
    simp only [matIntOn, Matrix.of_apply]
    simp_rw [coh_entry]
    rw [integral_const_mul, (hJ _).2]
  · intro j k
    simp_rw [coh_entry]
    exact (hJ _).1.const_mul _

lemma entInt_add (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    EntInt (fun t => F t + G t) := fun a b => by
  simp only [Matrix.add_apply]; exact (hF a b).add (hG a b)

lemma entInt_sub (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    EntInt (fun t => F t - G t) := fun a b => by
  simp only [Matrix.sub_apply]; exact (hF a b).sub (hG a b)

lemma entInt_smul (c : ℂ) (F : ℝ → Op n q) (hF : EntInt F) : EntInt (fun t => c • F t) :=
  fun a b => by simp only [Matrix.smul_apply, smul_eq_mul]; exact (hF a b).const_mul c

lemma entInt_mul_const (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    EntInt (fun t => F t * Y) := by
  have := entInt_conj 1 Y F hF
  simpa only [Matrix.one_mul] using this

lemma entInt_const_mul (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    EntInt (fun t => Y * F t) := by
  have := entInt_conj Y 1 F hF
  simpa only [Matrix.mul_one] using this

lemma matInt_mul_const (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    matInt (fun t => F t * Y) = matInt F * Y := by
  have := matInt_conj 1 Y F hF
  simpa only [Matrix.one_mul] using this

lemma matInt_const_mul (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    matInt (fun t => Y * F t) = Y * matInt F := by
  have := matInt_conj Y 1 F hF
  simpa only [Matrix.mul_one] using this

lemma DYD_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ ω : ℝ) (Y : Op n q) (j k) :
    (((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) j k =
      ∑ b, ∑ a, (star U * A * U) j a * Y a b * star ((star U * A * U) k b) *
        ((gammaM β σ ω * gh σ (ω - (E j - E a)) * gh σ (ω - (E k - E b)) : ℝ) : ℂ) := by
  unfold Dm
  generalize star U * A * U = B
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma entInt_DYD (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) :
    EntInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) := by
  intro j k
  simp_rw [DYD_apply]
  exact integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ =>
    ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _))

/-- the transition part `T(Y) = ∫ γ(ω) D(ω) Y D(ω)† dω` in the eigenbasis -/
lemma Tm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) (j k) :
    matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) j k =
      ∑ b, ∑ a, (star U * A * U) j a * Y a b * star ((star U * A * U) k b) *
        (I1 β σ (E j - E a) (E k - E b) : ℂ) := by
  simp only [matInt, Matrix.of_apply]
  simp_rw [DYD_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    · intro a _; exact ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _
  · intro b _
    exact integrable_finsetSum _ (fun a _ => ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _)

/-- the dissipative integrand commutes with the change of basis -/
lemma dis_conj (U : Op n q) (hU : star U * U = 1) (D Y : Op n q) (g : ℂ) :
    g • ((U * D * star U) * (U * Y * star U) * (U * D * star U)ᴴ -
      (1 / 2 : ℂ) • ((U * D * star U)ᴴ * (U * D * star U) * (U * Y * star U) +
        (U * Y * star U) * ((U * D * star U)ᴴ * (U * D * star U)))) =
    U * (g • (D * Y * Dᴴ - (1 / 2 : ℂ) • (Dᴴ * D * Y + Y * (Dᴴ * D)))) * star U := by
  rw [conj_ct]
  simp only [Matrix.mul_assoc, unit_cancel U hU, smul_sub, smul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma X_conj (U : Op n q) (hU' : U * star U = 1) (X : Op n q) :
    X = U * (star U * X * U) * star U := by
  simp only [← Matrix.mul_assoc, hU', Matrix.one_mul]
  simp only [Matrix.mul_assoc, hU', Matrix.mul_one]

/-- the dissipative integrand of Definition 2.17 -/
noncomputable def disF (G : Op n q) (β σ : ℝ) (A X : Op n q) (ω : ℝ) : Op n q :=
  ((gammaM β σ ω : ℝ) : ℂ) •
    (oft G σ A ω * X * (oft G σ A ω)ᴴ -
      (1 / 2 : ℂ) • ((oft G σ A ω)ᴴ * oft G σ A ω * X + X * ((oft G σ A ω)ᴴ * oft G σ A ω)))

lemma lindbladSigma_eq (G : Op n q) (β σ : ℝ) (A X : Op n q) :
    lindbladSigma G β σ A X = (-Complex.I) • (coherent G β σ A * X - X * coherent G β σ A) +
      matInt (disF G β σ A X) := rfl

/-- the inner (eigenbasis) dissipative integrand -/
noncomputable def innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ)
    (Y : Op n q) (ω : ℝ) : Op n q :=
  ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ -
    (1 / 2 : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω * Y + Y * ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)))

lemma disF_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hσ : 0 < σ) (X : Op n q)
    (ω : ℝ) :
    disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A X ω =
      U * innerF U A E β σ (star U * X * U) ω * star U := by
  unfold disF innerF
  rw [oft_eig U hU hU' E A σ hσ]
  conv_lhs => rw [X_conj U hU' X]
  exact dis_conj U hU _ _ _

lemma innerF_split (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ)
    (Y : Op n q) (ω : ℝ) :
    innerF U A E β σ Y ω =
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
  unfold innerF
  rw [smul_sub, smul_comm _ (1 / 2 : ℂ), smul_add, Matrix.smul_mul, Matrix.mul_smul]

lemma entInt_innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) : EntInt (innerF U A E β σ Y) := by
  have h := entInt_sub _ _ (entInt_DYD U A E β σ hβ hσ Y)
    (entInt_smul (1 / 2 : ℂ) _ (entInt_add _ _
      (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ))))
  have hfun : innerF U A E β σ Y = fun ω =>
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
    funext ω; exact innerF_split U A E β σ Y ω
  rw [hfun]; exact h

lemma matInt_innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) :
    matInt (innerF U A E β σ Y) =
      matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) -
        (1 / 2 : ℂ) • (Mm U A E β σ * Y + Y * Mm U A E β σ) := by
  have hfun : innerF U A E β σ Y = fun ω =>
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
    funext ω; exact innerF_split U A E β σ Y ω
  rw [hfun, matInt_sub _ _ (entInt_DYD U A E β σ hβ hσ Y)
    (entInt_smul (1 / 2 : ℂ) _ (entInt_add _ _
      (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ))))]
  rw [matInt_smul, matInt_add _ _ (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ)),
    matInt_mul_const _ _ (entInt_DmDm U A E β σ hβ hσ),
    matInt_const_mul _ _ (entInt_DmDm U A E β σ hβ hσ)]
  rfl

lemma entInt_disF (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (X : Op n q) : EntInt (disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A X) := by
  have := entInt_conj U (star U) _ (entInt_innerF U A E β σ hβ hσ (star U * X * U))
  intro a b
  refine (this a b).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [disF_eig U hU hU' E A β σ hσ]

/-- additivity of the dissipative integrand in `X` -/
lemma disF_add (G : Op n q) (β σ : ℝ) (A X X' : Op n q) (ω : ℝ) :
    disF G β σ A (X + X') ω = disF G β σ A X ω + disF G β σ A X' ω := by
  unfold disF
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

lemma disF_smul (G : Op n q) (β σ : ℝ) (A X : Op n q) (c : ℂ) (ω : ℝ) :
    disF G β σ A (c • X) ω = c • disF G β σ A X ω := by
  unfold disF
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

lemma lindbladSigma_add (G : Op n q) (β σ : ℝ) (A X X' : Op n q)
    (hint : ∀ X, EntInt (disF G β σ A X)) :
    lindbladSigma G β σ A (X + X') = lindbladSigma G β σ A X + lindbladSigma G β σ A X' := by
  simp only [lindbladSigma_eq]
  have : disF G β σ A (X + X') = fun ω => disF G β σ A X ω + disF G β σ A X' ω := by
    funext ω; exact disF_add G β σ A X X' ω
  rw [this, matInt_add _ _ (hint X) (hint X')]
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

lemma lindbladSigma_smul (G : Op n q) (β σ : ℝ) (A X : Op n q) (c : ℂ) :
    lindbladSigma G β σ A (c • X) = c • lindbladSigma G β σ A X := by
  simp only [lindbladSigma_eq]
  have : disF G β σ A (c • X) = fun ω => c • disF G β σ A X ω := by
    funext ω; exact disF_smul G β σ A X c ω
  rw [this, matInt_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- `tr[ρ N†[O]] = tr[O N[ρ]]` for a linear superoperator `N` -/
lemma trace_adjointSO (N : Op n q →ₗ[ℂ] Op n q) (ρ O : Op n q) :
    trace (ρ * adjointSO N O) = trace (O * N ρ) := by
  have hρ := matrix_eq_sum_single ρ
  conv_rhs => rw [hρ]
  simp only [map_sum, Matrix.mul_sum, trace_sum]
  simp only [trace, Matrix.diag, Matrix.mul_apply, adjointSO, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  have : single y z (ρ y z) = ρ y z • single y z (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- the scalar identity behind detailed balance:
`½ tanh(β(E_j-E_k)/4)(p_k - p_j) - ½(p_k + p_j) = -Z⁻¹ e^{-β(E_j+E_k)/2}`. -/
lemma tanh_scalar (β Z ej ek : ℝ) :
    1 / 2 * Real.tanh (β * (ej - ek) / 4) *
        (Z⁻¹ * Real.exp (-(β * ek)) - Z⁻¹ * Real.exp (-(β * ej))) -
      1 / 2 * (Z⁻¹ * Real.exp (-(β * ek)) + Z⁻¹ * Real.exp (-(β * ej))) =
      -(Z⁻¹ * Real.exp (-(β * (ej + ek)) / 2)) := by
  set x := β * (ej - ek) / 4 with hx
  set m := Real.exp (-(β * (ej + ek)) / 2) with hm
  set u := Real.exp x with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hj : Real.exp (-(β * ej)) = m * (u ^ 2)⁻¹ := by
    rw [hm, hu, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1; rw [hx]; push_cast; ring
  have hk : Real.exp (-(β * ek)) = m * u ^ 2 := by
    rw [hm, hu, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; rw [hx]; push_cast; ring
  have ht : Real.tanh x = (u - u⁻¹) / (u + u⁻¹) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ← hu, Real.exp_neg, ← hu]
    field_simp
  rw [ht, hj, hk]
  have h1 : u + u⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- one entry of `L[ρ]` in the eigenbasis vanishes -/
lemma bracket_entry_zero (B : Op n q) (hB : Bᴴ = B) (E : QAlgorithms.Qubits (n * q) → ℝ)
    (β σ Z : ℝ) (hσ : 0 < σ) (j k : QAlgorithms.Qubits (n * q)) :
    (∑ a, B j a * ((Z⁻¹ * Real.exp (-(β * E a)) : ℝ) : ℂ) * star (B k a) *
        (I1 β σ (E j - E a) (E k - E a) : ℂ)) +
      (∑ l, star (B l j) * B l k * (I1 β σ (E l - E j) (E l - E k) : ℂ)) *
        ((-Complex.I) * (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ)) *
            (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) - ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) -
          (1 / 2 : ℂ) * (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) +
            ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ))) = 0 := by
  have hstar : ∀ a b, star (B a b) = B b a := by
    intro a b
    have := congrFun (congrFun hB b) a
    rw [conjTranspose_apply] at this
    exact this
  have hs : (-Complex.I) * (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ)) *
        (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) - ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) -
      (1 / 2 : ℂ) * (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) +
        ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) =
      ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ) := by
    have hI2 : ∀ T : ℂ, (-Complex.I) * (Complex.I / 2 * T) = (1 / 2 : ℂ) * T := by
      intro T
      rw [show (-Complex.I) * (Complex.I / 2 * T) = -(Complex.I * Complex.I) / 2 * T by ring,
        Complex.I_mul_I]
      ring
    rw [hI2, ← tanh_scalar β Z (E j) (E k)]
    push_cast
    ring
  rw [hs, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [hstar l j, ← hstar k l]
  have hdb := I1_detailed_balance β σ (E j - E l) (E k - E l) hσ
  rw [show -(E j - E l) = E l - E j by ring, show -(E k - E l) = E l - E k by ring] at hdb
  rw [← hdb]
  have hexp : Real.exp (β * (E j - E l + (E k - E l)) / 2) *
      (Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) = Z⁻¹ * Real.exp (-(β * E l)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have : ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
      ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ) =
      -(((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) * (I1 β σ (E j - E l) (E k - E l) : ℂ)) := by
    rw [← hexp]; push_cast; ring
  calc B j l * ((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) * star (B k l) *
        (I1 β σ (E j - E l) (E k - E l) : ℂ) +
      B j l * star (B k l) *
        ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
        ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ)
      = B j l * star (B k l) * (((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) *
          (I1 β σ (E j - E l) (E k - E l) : ℂ) +
        ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
        ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ)) := by ring
    _ = 0 := by rw [this]; ring

/-- **Detailed balance**: `L_{G,a}[ρ_G] = 0` in the eigenbasis of `G`. -/
lemma lindblad_rho_zero (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (hB : (star U * A * U)ᴴ = star U * A * U)
    (β σ Z : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (hJ : ∀ ν : ℝ, IntegrableOn (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
        Complex.I / 2 * (Real.tanh (β * ν / 4) : ℂ)) :
    lindbladSigma (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A
      (U * diagonal (fun j => ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) * star U) = 0 := by
  set Dp : Op n q := diagonal (fun j => ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) with hDp
  rw [lindbladSigma_eq, coherent_eig U hU hU' E A β σ hβ hσ _ hJ]
  have hY : star U * (U * Dp * star U) * U = Dp := by
    simp only [Matrix.mul_assoc, unit_cancel U hU, hU, Matrix.mul_one]
  have hdis : matInt (disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (U * Dp * star U)) =
      U * matInt (innerF U A E β σ Dp) * star U := by
    have : disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (U * Dp * star U) =
        fun ω => U * innerF U A E β σ Dp ω * star U := by
      funext ω; rw [disF_eig U hU hU' E A β σ hσ, hY]
    rw [this, matInt_conj _ _ _ (entInt_innerF U A E β σ hβ hσ Dp)]
  rw [hdis, matInt_innerF U A E β σ hβ hσ Dp]
  set C' : Op n q := Matrix.of (fun j k => Mm U A E β σ j k *
    (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ))) with hC'
  set T' := matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Dp * (Dm U A E σ ω)ᴴ))
    with hT'
  have key : (-Complex.I) • (C' * Dp - Dp * C') +
      (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ)) = 0 := by
    ext j k
    have h0 := bracket_entry_zero (star U * A * U) hB E β σ Z hσ j k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hDp,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hC', Matrix.of_apply, Matrix.zero_apply]
    rw [hT', Tm_apply U A E β σ hβ hσ, Mm_apply U A E β σ hβ hσ]
    simp only [hDp, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination h0
  calc (-Complex.I) • (U * C' * star U * (U * Dp * star U) - U * Dp * star U * (U * C' * star U)) +
        U * (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ)) * star U
      = U * ((-Complex.I) • (C' * Dp - Dp * C') +
        (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ))) * star U := by
        simp only [Matrix.mul_assoc, unit_cancel U hU, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

end W54

end SpecPart

section FinalPart

open Matrix MeasureTheory

namespace W54
open StationarityTest

/-- single-qubit Pauli matrices are Hermitian -/
lemma pauli1_star (c : Fin 4) (u v : Bool) : star (pauli1 c u v) = pauli1 c v u := by
  fin_cases c <;> cases u <;> cases v <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

/-- Pauli strings are Hermitian -/
lemma pauli_mat_herm {n q : ℕ} (P : PauliString n q) : (P.mat)ᴴ = P.mat := by
  ext y z
  simp only [conjTranspose_apply, PauliString.mat, Matrix.of_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [star_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact pauli1_star _ _ _

/-- the Hamiltonian is Hermitian -/
lemma ham_herm {n q k : ℕ} (Γ : Finset (KLocal n q k)) (h : KLocal n q k → ℝ) :
    (ham Γ h).IsHermitian := by
  unfold ham Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [conjTranspose_smul, pauli_mat_herm]
  congr 1
  simp [Complex.conj_ofReal]

lemma adjointSO_sum {n q : ℕ} {ι : Type*} (s : Finset ι) (L : ι → Op n q → Op n q) (O : Op n q) :
    adjointSO (fun X => ∑ a ∈ s, L a X) O = ∑ a ∈ s, adjointSO (L a) O := by
  ext y z
  simp only [adjointSO, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_sum, trace_sum]

lemma gibbs_eq {n q : ℕ} (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (H : Op n q)
    (hHE : H = U * diagonal (fun j => (E j : ℂ)) * star U) (β : ℝ) :
    gibbs β H = U * diagonal (fun j => (((partitionFn β H)⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) *
      star U := by
  have hexp : NormedSpace.exp ((-(β : ℂ)) • H) =
      U * diagonal (fun j => Complex.exp (-(β : ℂ) * E j)) * star U := by
    rw [hHE, exp_conj_diag U hU hU' E]
  unfold gibbs
  rw [hexp, smul_conj]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    push_cast
    ring_nf
  · simp [diagonal_apply_ne _ hab]

end W54

end FinalPart


section LipPart

open Matrix
open scoped Matrix.Norms.L2Operator

namespace W54
open StationarityTest

variable {n q : ℕ}

lemma specNorm_eq (M : Op n q) : QAlgorithms.specNorm M = ‖M‖ := rfl

lemma smul_I_skew (K : Op n q) (hK : K.IsHermitian) (s : ℝ) :
    (Complex.I * s) • K ∈ skewAdjoint (Op n q) := by
  rw [skewAdjoint.mem_iff, star_smul, star_eq_conjTranspose, hK.eq]
  have : star (Complex.I * (s : ℂ)) = -(Complex.I * s) := by
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [this, neg_smul]

lemma norm_exp_I_le (K : Op n q) (hK : K.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((Complex.I * s) • K)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ (Op n q) := NormedAlgebra.restrictScalars ℚ ℂ (Op n q)
  exact (CStarRing.norm_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (smul_I_skew K hK s))).le

lemma norm_I_smul (X : Op n q) : ‖Complex.I • X‖ = ‖X‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

lemma smul_I_form (K : Op n q) (y : ℝ) : (Complex.I * y) • K = (y : ℂ) • (Complex.I • K) := by
  rw [smul_smul, mul_comm Complex.I]

lemma norm_exp_I_le' (K : Op n q) (hK : K.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((s : ℂ) • (Complex.I • K))‖ ≤ 1 := by
  rw [← smul_I_form]; exact norm_exp_I_le K hK s

/-- Duhamel bound, `u ≥ 0` -/
lemma duhamel_nonneg (H G : Op n q) (hH : H.IsHermitian) (hG : G.IsHermitian) (u : ℝ)
    (hu : 0 ≤ u) :
    ‖NormedSpace.exp ((Complex.I * u) • H) - NormedSpace.exp ((Complex.I * u) • G)‖ ≤
      u * ‖H - G‖ := by
  set X : Op n q := Complex.I • H with hX
  set Y : Op n q := Complex.I • G with hY
  set F : ℝ → Op n q := fun s => NormedSpace.exp ((s : ℂ) • X) *
    NormedSpace.exp (((u - s : ℝ) : ℂ) • Y) with hF
  have hA : ∀ s : ℝ, _ := fun s : ℝ => (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (s : ℂ)).scomp s
      Complex.ofRealCLM.hasDerivAt
  have hh : ∀ s : ℝ, HasDerivAt (fun y : ℝ => ((u - y : ℝ) : ℂ)) (((-1 : ℝ)) : ℂ) s := fun s =>
      HasDerivAt.ofReal_comp (by simpa using (hasDerivAt_id s).const_sub u)
  have hB : ∀ s : ℝ, _ := fun s : ℝ =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) Y (((u - s : ℝ)) : ℂ)).scomp s (hh s)
  have hXY : X - Y = Complex.I • (H - G) := by rw [hX, hY, smul_sub]
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (a := 0) (b := u)
    (C := ‖H - G‖) (fun s _ => ((hA s).mul (hB s)).hasDerivWithinAt) (by
      intro s _
      simp only [Function.comp, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
        Complex.ofReal_neg, neg_smul, mul_neg]
      have e : NormedSpace.exp ((s : ℂ) • X) * X * NormedSpace.exp (((u - s : ℝ) : ℂ) • Y) +
          -(NormedSpace.exp ((s : ℂ) • X) * (Y * NormedSpace.exp (((u - s : ℝ) : ℂ) • Y))) =
          NormedSpace.exp ((s : ℂ) • X) * (X - Y) * NormedSpace.exp (((u - s : ℝ) : ℂ) • Y) := by
        noncomm_ring
      rw [e, hXY]
      calc _ ≤ ‖NormedSpace.exp ((s : ℂ) • X) * (Complex.I • (H - G))‖ *
            ‖NormedSpace.exp (((u - s : ℝ) : ℂ) • Y)‖ := norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp ((s : ℂ) • X)‖ * ‖Complex.I • (H - G)‖) * 1 := by
            gcongr
            · exact norm_mul_le _ _
            · exact norm_exp_I_le' G hG _
        _ ≤ (1 * ‖H - G‖) * 1 := by
            gcongr
            · exact norm_exp_I_le' H hH _
            · rw [norm_I_smul]
        _ = ‖H - G‖ := by ring) u ⟨hu, le_refl u⟩
  have hFu : F u = NormedSpace.exp ((Complex.I * u) • H) := by
    simp only [hF, sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    rw [smul_I_form]
  have hF0 : F 0 = NormedSpace.exp ((Complex.I * u) • G) := by
    simp only [hF, sub_zero, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    rw [smul_I_form]
  rw [hFu, hF0] at key
  linarith

/-- Duhamel bound: `‖e^{iuH} - e^{iuG}‖ ≤ |u| ‖H - G‖` -/
lemma duhamel (H G : Op n q) (hH : H.IsHermitian) (hG : G.IsHermitian) (u : ℝ) :
    ‖NormedSpace.exp ((Complex.I * u) • H) - NormedSpace.exp ((Complex.I * u) • G)‖ ≤
      |u| * ‖H - G‖ := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact duhamel_nonneg H G hH hG u hu
  · have h := duhamel_nonneg (-H) (-G) hH.neg hG.neg (-u) (by linarith)
    have e1 : ∀ K : Op n q, (Complex.I * ((-u : ℝ) : ℂ)) • (-K) = (Complex.I * u) • K := by
      intro K; push_cast; rw [smul_neg, ← neg_smul]; congr 1; ring
    rw [e1, e1, show -H - -G = -(H - G) by abel, norm_neg] at h
    rw [abs_of_nonpos hu]
    exact h

/-- `‖A_H(u) - A_G(u)‖ ≤ 2|u| ‖H - G‖ ‖A‖` -/
lemma heis_diff_norm (H G : Op n q) (hH : H.IsHermitian) (hG : G.IsHermitian) (u : ℝ)
    (A : Op n q) : ‖heis H u A - heis G u A‖ ≤ 2 * |u| * ‖H - G‖ * ‖A‖ := by
  unfold heis
  have e : ∀ K : Op n q, (-(Complex.I * u)) • K = (Complex.I * ((-u : ℝ) : ℂ)) • K := by
    intro K; push_cast; ring_nf
  rw [e H, e G]
  set EH := NormedSpace.exp ((Complex.I * u) • H)
  set EG := NormedSpace.exp ((Complex.I * u) • G)
  set EH' := NormedSpace.exp ((Complex.I * ((-u : ℝ) : ℂ)) • H)
  set EG' := NormedSpace.exp ((Complex.I * ((-u : ℝ) : ℂ)) • G)
  have h1 : ‖EH - EG‖ ≤ |u| * ‖H - G‖ := duhamel H G hH hG u
  have h2 : ‖EH' - EG'‖ ≤ |-u| * ‖H - G‖ := duhamel H G hH hG (-u)
  have h3 : ‖EH'‖ ≤ 1 := norm_exp_I_le H hH _
  have h4 : ‖EG‖ ≤ 1 := norm_exp_I_le G hG _
  have : EH * A * EH' - EG * A * EG' = (EH - EG) * A * EH' + EG * A * (EH' - EG') := by
    noncomm_ring
  rw [this]
  rw [abs_neg] at h2
  calc ‖(EH - EG) * A * EH' + EG * A * (EH' - EG')‖
      ≤ ‖(EH - EG) * A * EH'‖ + ‖EG * A * (EH' - EG')‖ := norm_add_le _ _
    _ ≤ ‖EH - EG‖ * ‖A‖ * ‖EH'‖ + ‖EG‖ * ‖A‖ * ‖EH' - EG'‖ := by
        gcongr <;> exact norm_mul₃_le
    _ ≤ (|u| * ‖H - G‖) * ‖A‖ * 1 + 1 * ‖A‖ * (|u| * ‖H - G‖) := by gcongr
    _ = 2 * |u| * ‖H - G‖ * ‖A‖ := by ring

lemma heis_norm (K : Op n q) (hK : K.IsHermitian) (u : ℝ) (A : Op n q) :
    ‖heis K u A‖ ≤ ‖A‖ := by
  unfold heis
  have e : (-(Complex.I * u)) • K = (Complex.I * ((-u : ℝ) : ℂ)) • K := by push_cast; ring_nf
  rw [e]
  calc _ ≤ ‖NormedSpace.exp ((Complex.I * u) • K)‖ * ‖A‖ *
        ‖NormedSpace.exp ((Complex.I * ((-u : ℝ) : ℂ)) • K)‖ := norm_mul₃_le
    _ ≤ 1 * ‖A‖ * 1 := by
        gcongr
        · exact norm_exp_I_le K hK _
        · exact norm_exp_I_le K hK _
    _ = ‖A‖ := by ring

/-- the Euclidean norm of a vector -/
noncomputable def vn (v : QAlgorithms.Qubits (n * q) → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv (QAlgorithms.Qubits (n * q)) ℂ).symm v‖

lemma vn_nonneg (v : QAlgorithms.Qubits (n * q) → ℂ) : 0 ≤ vn v := norm_nonneg _

lemma vn_sq (v : QAlgorithms.Qubits (n * q) → ℂ) : vn v ^ 2 = ∑ y, ‖v y‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

lemma vn_mulVec (A : Op n q) (v : QAlgorithms.Qubits (n * q) → ℂ) : vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A _

/-- Cauchy–Schwarz -/
lemma inner_le (a b : QAlgorithms.Qubits (n * q) → ℂ) : ‖star a ⬝ᵥ b‖ ≤ vn a * vn b := by
  have := norm_inner_le_norm (𝕜 := ℂ)
    ((EuclideanSpace.equiv (QAlgorithms.Qubits (n * q)) ℂ).symm a)
    ((EuclideanSpace.equiv (QAlgorithms.Qubits (n * q)) ℂ).symm b)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  rw [dotProduct_comm]
  exact this

lemma vn_sq_eq_inner (v : QAlgorithms.Qubits (n * q) → ℂ) :
    ((vn v ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [vn_sq]
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Complex.conj_mul', Complex.star_def]

/-- an operator-norm bound from a bound on matrix elements -/
lemma opnorm_le_of (M : Op n q) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ φ ψ : QAlgorithms.Qubits (n * q) → ℂ, ‖star φ ⬝ᵥ (M *ᵥ ψ)‖ ≤ B * vn φ * vn ψ) :
    ‖M‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB (fun x => ?_)
  set ψ : QAlgorithms.Qubits (n * q) → ℂ := (EuclideanSpace.equiv _ ℂ) x with hψ
  have hx : x = (EuclideanSpace.equiv (QAlgorithms.Qubits (n * q)) ℂ).symm ψ := by
    rw [hψ]; simp
  have hw : ((toEuclideanLin (𝕜 := ℂ) (m := QAlgorithms.Qubits (n * q))
      (n := QAlgorithms.Qubits (n * q))).trans LinearMap.toContinuousLinearMap M) x =
      (EuclideanSpace.equiv (QAlgorithms.Qubits (n * q)) ℂ).symm (M *ᵥ ψ) := by
    rw [hx]; rfl
  rw [hw]
  change vn (M *ᵥ ψ) ≤ B * vn ψ
  have key := h (M *ᵥ ψ) ψ
  rw [← vn_sq_eq_inner, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at key
  rcases eq_or_lt_of_le (vn_nonneg (M *ᵥ ψ)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hB (vn_nonneg ψ)
  · have : vn (M *ᵥ ψ) * vn (M *ᵥ ψ) ≤ (B * vn ψ) * vn (M *ᵥ ψ) := by nlinarith
    exact le_of_mul_le_mul_right this hpos

section Moments
open MeasureTheory Set

lemma gauss_int (a : ℝ) (ha : 0 < a) : Integrable (fun v : ℝ => Real.exp (-a * v ^ 2)) :=
  integrable_exp_neg_mul_sq ha

lemma gauss_mom1_int (a : ℝ) (ha : 0 < a) :
    Integrable (fun v : ℝ => v * Real.exp (-a * v ^ 2)) := integrable_mul_exp_neg_mul_sq ha

lemma gauss_mom2_int (a : ℝ) (ha : 0 < a) :
    Integrable (fun v : ℝ => v ^ 2 * Real.exp (-a * v ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  norm_cast

lemma gauss_mom1 (a : ℝ) : ∫ v : ℝ, v * Real.exp (-a * v ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun v : ℝ => v * Real.exp (-a * v ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at h ⊢
  linarith

lemma gauss_mom2 (a : ℝ) (ha : 0 < a) :
    ∫ v : ℝ, v ^ 2 * Real.exp (-a * v ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have h1 := integral_comp_abs (f := fun v : ℝ => v ^ 2 * Real.exp (-a * v ^ 2))
  simp only [sq_abs] at h1
  rw [h1]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := a) (by norm_num)
    (by norm_num) ha
  have h3 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-a * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    norm_cast
  rw [h3, h2]
  have hG : Real.Gamma ((2 + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG]
  have hp : a ^ (-((2 : ℝ) + 1) / 2) = (a * Real.sqrt a)⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hp, Real.sqrt_div (Real.pi_pos.le)]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  field_simp

lemma fprod_eq (σ s1 s2 u : ℝ) (hσ : 0 ≤ σ) :
    filterF σ (u - s1) * filterF σ (u - s2) =
      (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2))) *
        Real.exp (-(2 * σ ^ 2) * (u - (s1 + s2) / 2) ^ 2) := by
  unfold filterF
  have hc : Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)) =
      σ * Real.sqrt (2 / Real.pi) := Real.mul_self_sqrt (by positivity)
  calc Real.exp (-(σ ^ 2 * (u - s1) ^ 2)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)) *
        (Real.exp (-(σ ^ 2 * (u - s2) ^ 2)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)))
      = (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi))) *
        (Real.exp (-(σ ^ 2 * (u - s1) ^ 2)) * Real.exp (-(σ ^ 2 * (u - s2) ^ 2))) := by ring
    _ = (σ * Real.sqrt (2 / Real.pi)) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2) +
        -(2 * σ ^ 2) * (u - (s1 + s2) / 2) ^ 2) := by
        rw [hc, ← Real.exp_add]; congr 2; ring
    _ = _ := by rw [Real.exp_add]; ring

lemma sqrt_const (σ : ℝ) (hσ : 0 < σ) :
    σ * Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) = 1 := by
  have hpi := Real.pi_pos
  rw [mul_assoc, ← Real.sqrt_mul (by positivity),
    show 2 / Real.pi * (Real.pi / (2 * σ ^ 2)) = (1 / σ) ^ 2 by field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp

lemma fprod_integrable (σ s1 s2 : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : ℝ => filterF σ (u - s1) * filterF σ (u - s2)) := by
  have h := ((gauss_int (2 * σ ^ 2) (by positivity)).comp_sub_right ((s1 + s2) / 2)).const_mul
    (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)))
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [fprod_eq σ s1 s2 u hσ.le]

lemma fprod_integral (σ s1 s2 : ℝ) (hσ : 0 < σ) :
    ∫ u : ℝ, filterF σ (u - s1) * filterF σ (u - s2) = Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) := by
  simp_rw [fprod_eq σ s1 s2 _ hσ.le]
  rw [integral_const_mul, integral_sub_right_eq_self (fun v => Real.exp (-(2 * σ ^ 2) * v ^ 2)),
    integral_gaussian]
  rw [show σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) *
      Real.sqrt (Real.pi / (2 * σ ^ 2)) = (σ * Real.sqrt (2 / Real.pi) *
      Real.sqrt (Real.pi / (2 * σ ^ 2))) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) by ring,
    sqrt_const σ hσ, one_mul]

lemma fprod_mom2_integrable (σ s1 s2 : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : ℝ => filterF σ (u - s1) * filterF σ (u - s2) * u ^ 2) := by
  set m := (s1 + s2) / 2
  set a := 2 * σ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have h0 := ((gauss_mom2_int a ha0).add (((gauss_mom1_int a ha0).const_mul (2 * m)).add
    ((gauss_int a ha0).const_mul (m ^ 2)))).comp_sub_right m
  have h1 := h0.const_mul (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)))
  refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  rw [fprod_eq σ s1 s2 u hσ.le, ← ha]
  ring

lemma fprod_mom2 (σ s1 s2 : ℝ) (hσ : 0 < σ) :
    ∫ u : ℝ, filterF σ (u - s1) * filterF σ (u - s2) * u ^ 2 =
      Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) * (((s1 + s2) / 2) ^ 2 + 1 / (4 * σ ^ 2)) := by
  set m := (s1 + s2) / 2 with hm
  set a := 2 * σ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have e : ∀ u : ℝ, filterF σ (u - s1) * filterF σ (u - s2) * u ^ 2 =
      (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2))) *
      (fun v : ℝ => v ^ 2 * Real.exp (-a * v ^ 2) + (2 * m * (v * Real.exp (-a * v ^ 2)) +
        m ^ 2 * Real.exp (-a * v ^ 2))) (u - m) := by
    intro u
    rw [fprod_eq σ s1 s2 u hσ.le, ← ha]
    simp only
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun v : ℝ => v ^ 2 * Real.exp (-a * v ^ 2) + (2 * m * (v * Real.exp (-a * v ^ 2)) +
        m ^ 2 * Real.exp (-a * v ^ 2)))]
  have hg1 : Integrable (fun v : ℝ => 2 * m * (v * Real.exp (-a * v ^ 2))) :=
    (gauss_mom1_int a ha0).const_mul _
  have hg2 : Integrable (fun v : ℝ => m ^ 2 * Real.exp (-a * v ^ 2)) :=
    (gauss_int a ha0).const_mul _
  have hg12 : Integrable (fun v : ℝ => 2 * m * (v * Real.exp (-a * v ^ 2)) +
      m ^ 2 * Real.exp (-a * v ^ 2)) := hg1.add hg2
  rw [integral_add (gauss_mom2_int a ha0) hg12, integral_add hg1 hg2, integral_const_mul,
    integral_const_mul, gauss_mom1, gauss_mom2 a ha0, integral_gaussian]
  have hsc := sqrt_const σ hσ
  rw [ha]
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  calc σ * Real.sqrt (2 / Real.pi) * Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) *
        (Real.sqrt (Real.pi / (2 * σ ^ 2)) / (2 * (2 * σ ^ 2)) +
          (2 * m * 0 + m ^ 2 * Real.sqrt (Real.pi / (2 * σ ^ 2))))
      = (σ * Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2))) *
        Real.exp (-(σ ^ 2 * (s1 - s2) ^ 2 / 2)) * (m ^ 2 + 1 / (4 * σ ^ 2)) := by
        field_simp; ring
    _ = _ := by rw [hsc, one_mul]

end Moments

section GI
open MeasureTheory

/-- the Fourier transform `e^{-ixs} ĝ(x)` of the shifted filter `f(· - s)` -/
noncomputable def kern (σ s x : ℝ) : ℂ := Complex.exp (-(Complex.I * x * s)) * (gh σ x : ℂ)

/-- the common closed form of both sides of the Gaussian Plancherel identity -/
noncomputable def Phi (σ s1 s2 l1 l2 : ℝ) : ℂ :=
  Complex.exp (((-(σ ^ 2 * (s1 - s2) ^ 2 / 2) - (l1 - l2) ^ 2 / (8 * σ ^ 2) : ℝ) : ℂ) +
    Complex.I * (((l2 - l1) * (s1 + s2) / 2 : ℝ) : ℂ))

lemma gK_sq (σ : ℝ) (hσ : 0 < σ) : gK σ ^ 2 * Real.sqrt (2 * Real.pi * σ ^ 2) = 1 := by
  have hpi := Real.pi_pos
  unfold gK
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow,
    Real.sq_sqrt (by positivity)]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le,
    show Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi from
      Real.sqrt_div (by norm_num) _,
    Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  field_simp
  rw [h2]

lemma GI_lhs (σ s1 s2 l1 l2 : ℝ) (hσ : 0 < σ) :
    Integrable (fun ω : ℝ => star (kern σ s1 (ω - l1)) * kern σ s2 (ω - l2)) ∧
    ∫ ω : ℝ, star (kern σ s1 (ω - l1)) * kern σ s2 (ω - l2) = Phi σ s1 s2 l1 l2 := by
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  set b : ℂ := -(1 / (2 * (σ : ℂ) ^ 2)) with hbdef
  set c : ℂ := (((l1 + l2) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((s1 - s2 : ℝ) : ℂ) with hcdef
  set d : ℂ := ((-(l1 ^ 2 + l2 ^ 2) / (4 * σ ^ 2) : ℝ) : ℂ) -
    Complex.I * ((l1 * s1 - l2 * s2 : ℝ) : ℂ) with hddef
  have hb : b.re < 0 := by
    have : b = ((-(1 / (2 * σ ^ 2)) : ℝ) : ℂ) := by rw [hbdef]; push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < 1 / (2 * σ ^ 2) := by positivity
    linarith
  have hpt : ∀ ω : ℝ, star (kern σ s1 (ω - l1)) * kern σ s2 (ω - l2) =
      ((gK σ ^ 2 : ℝ) : ℂ) * Complex.exp (b * (ω : ℂ) ^ 2 + c * ω + d) := by
    intro ω
    unfold kern gh
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    calc _ = (gK σ : ℂ) ^ 2 * (Complex.exp (-(((ω : ℂ) - l1) ^ 2 / (4 * (σ : ℂ) ^ 2))) *
          Complex.exp (-(-Complex.I * ((ω : ℂ) - l1) * s1)) *
          Complex.exp (-(Complex.I * ((ω : ℂ) - l2) * s2)) *
          Complex.exp (-(((ω : ℂ) - l2) ^ 2 / (4 * (σ : ℂ) ^ 2)))) := by ring
      _ = (gK σ : ℂ) ^ 2 * Complex.exp (-(((ω : ℂ) - l1) ^ 2 / (4 * (σ : ℂ) ^ 2)) +
          -(-Complex.I * ((ω : ℂ) - l1) * s1) + -(Complex.I * ((ω : ℂ) - l2) * s2) +
          -(((ω : ℂ) - l2) ^ 2 / (4 * (σ : ℂ) ^ 2))) := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
      _ = _ := by
          congr 2
          rw [hbdef, hcdef, hddef]
          push_cast
          field_simp
          ring
  constructor
  · exact ((integrable_cexp_quadratic' hb c d).const_mul _).congr
      (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
  · simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_quadratic hb]
    have hpi := Real.pi_pos
    have e1 : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · rw [hbdef]; push_cast; field_simp
      · push_cast; ring
    rw [e1]
    unfold Phi
    rw [show ((gK σ ^ 2 : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) *
        Complex.exp (d - c ^ 2 / (4 * b))) =
        ((gK σ ^ 2 * Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) * Complex.exp (d - c ^ 2 / (4 * b))
        by push_cast; ring, gK_sq σ hσ, Complex.ofReal_one, one_mul]
    congr 1
    rw [hbdef, hcdef, hddef]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

lemma GI_rhs (σ s1 s2 l1 l2 : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : ℝ => ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * u * ((l2 - l1 : ℝ) : ℂ))) ∧
    ∫ u : ℝ, ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * u * ((l2 - l1 : ℝ) : ℂ)) = Phi σ s1 s2 l1 l2 := by
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  set b : ℂ := -(2 * (σ : ℂ) ^ 2) with hbdef
  set c : ℂ := ((2 * σ ^ 2 * (s1 + s2) : ℝ) : ℂ) + Complex.I * ((l2 - l1 : ℝ) : ℂ) with hcdef
  set d : ℂ := ((-(σ ^ 2 * (s1 ^ 2 + s2 ^ 2)) : ℝ) : ℂ) with hddef
  have hb : b.re < 0 := by
    have : b = ((-(2 * σ ^ 2)) : ℝ) := by rw [hbdef]; push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < 2 * σ ^ 2 := by positivity
    linarith
  have hpt : ∀ u : ℝ, ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * u * ((l2 - l1 : ℝ) : ℂ)) =
      ((σ * Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * u + d) := by
    intro u
    have hc0 : Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)) =
        σ * Real.sqrt (2 / Real.pi) := Real.mul_self_sqrt (by positivity)
    have e : filterF σ (u - s1) * filterF σ (u - s2) =
        (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (σ * Real.sqrt (2 / Real.pi))) *
        (Real.exp (-(σ ^ 2 * (u - s1) ^ 2)) * Real.exp (-(σ ^ 2 * (u - s2) ^ 2))) := by
      unfold filterF; ring
    rw [e, hc0]
    push_cast
    rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    rw [hbdef, hcdef, hddef]
    push_cast
    ring
  constructor
  · exact ((integrable_cexp_quadratic' hb c d).const_mul _).congr
      (Filter.Eventually.of_forall fun u => (hpt u).symm)
  · simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_quadratic hb]
    have hpi := Real.pi_pos
    have e1 : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / (2 * σ ^ 2)) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · rw [hbdef]; push_cast; ring
      · push_cast; ring
    rw [e1]
    unfold Phi
    rw [show ((σ * Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
        (((Real.sqrt (Real.pi / (2 * σ ^ 2)) : ℝ) : ℂ) * Complex.exp (d - c ^ 2 / (4 * b))) =
        ((σ * Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (d - c ^ 2 / (4 * b)) by push_cast; ring, sqrt_const σ hσ,
      Complex.ofReal_one, one_mul]
    congr 1
    rw [hbdef, hcdef, hddef]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

end GI

section Planch
open MeasureTheory

variable {N : Type*} [Fintype N]

/-- frequency-domain vector `Σ_m k_s(ω - λ_m) c_m` -/
noncomputable def Fv (σ s : ℝ) {ι : Type*} [Fintype ι] (c : ι → N → ℂ) (l : ι → ℝ) (ω : ℝ) :
    N → ℂ := ∑ m, kern σ s (ω - l m) • c m

/-- time-domain vector `Σ_m e^{iuλ_m} c_m` -/
noncomputable def Tv {ι : Type*} [Fintype ι] (c : ι → N → ℂ) (l : ι → ℝ) (u : ℝ) : N → ℂ :=
  ∑ m, Complex.exp (Complex.I * u * l m) • c m

lemma ip_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι'] (g : ι → ℂ) (g' : ι' → ℂ)
    (c : ι → N → ℂ) (c' : ι' → N → ℂ) :
    star (∑ m, g m • c m) ⬝ᵥ (∑ m', g' m' • c' m') =
      ∑ m, ∑ m', star (g m) * g' m' * (star (c m) ⬝ᵥ c' m') := by
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
  ring

lemma exp_conj_mul (u a b : ℝ) :
    star (Complex.exp (Complex.I * u * a)) * Complex.exp (Complex.I * u * b) =
      Complex.exp (Complex.I * u * ((b - a : ℝ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Plancherel** for Gaussian-filtered trigonometric families (polarized form) -/
lemma planch (σ s1 s2 : ℝ) (hσ : 0 < σ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c : ι → N → ℂ) (l : ι → ℝ) (c' : ι' → N → ℂ) (l' : ι' → ℝ) :
    Integrable (fun ω : ℝ => star (Fv σ s1 c l ω) ⬝ᵥ Fv σ s2 c' l' ω) ∧
    Integrable (fun u : ℝ => ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
      (star (Tv c l u) ⬝ᵥ Tv c' l' u)) ∧
    ∫ ω : ℝ, star (Fv σ s1 c l ω) ⬝ᵥ Fv σ s2 c' l' ω =
      ∫ u : ℝ, ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
        (star (Tv c l u) ⬝ᵥ Tv c' l' u) := by
  have eL : ∀ ω : ℝ, star (Fv σ s1 c l ω) ⬝ᵥ Fv σ s2 c' l' ω =
      ∑ m, ∑ m', (star (c m) ⬝ᵥ c' m') *
        (star (kern σ s1 (ω - l m)) * kern σ s2 (ω - l' m')) := by
    intro ω
    unfold Fv
    rw [ip_sum_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
    ring
  have eR : ∀ u : ℝ, ((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
      (star (Tv c l u) ⬝ᵥ Tv c' l' u) =
      ∑ m, ∑ m', (star (c m) ⬝ᵥ c' m') *
        (((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * ((l' m' - l m : ℝ) : ℂ))) := by
    intro u
    unfold Tv
    rw [ip_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m' _ => ?_)
    rw [← exp_conj_mul]
    ring
  have iL : ∀ m m', Integrable (fun ω : ℝ => (star (c m) ⬝ᵥ c' m') *
      (star (kern σ s1 (ω - l m)) * kern σ s2 (ω - l' m'))) :=
    fun m m' => (GI_lhs σ s1 s2 (l m) (l' m') hσ).1.const_mul _
  have iR : ∀ m m', Integrable (fun u : ℝ => (star (c m) ⬝ᵥ c' m') *
      (((filterF σ (u - s1) * filterF σ (u - s2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * ((l' m' - l m : ℝ) : ℂ)))) :=
    fun m m' => (GI_rhs σ s1 s2 (l m) (l' m') hσ).1.const_mul _
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [eL]
    exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => iL m m'))
  · simp_rw [eR]
    exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => iR m m'))
  · simp_rw [eL, eR]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => iL m m')),
      integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => iR m m'))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum _ (fun m' _ => iL m m'), integral_finsetSum _ (fun m' _ => iR m m')]
    refine Finset.sum_congr rfl (fun m' _ => ?_)
    rw [integral_const_mul, integral_const_mul, (GI_lhs σ s1 s2 (l m) (l' m') hσ).2,
      (GI_rhs σ s1 s2 (l m) (l' m') hσ).2]

end Planch

section Families
open MeasureTheory

/-- the eigen-family coefficients of `b` for the jump `A` -/
noncomputable def cfam (U A : Op n q) (b : QAlgorithms.Qubits (n * q) → ℂ) :
    QAlgorithms.Qubits (n * q) × QAlgorithms.Qubits (n * q) → QAlgorithms.Qubits (n * q) → ℂ :=
  fun jk y => U y jk.1 * (star U * A * U) jk.1 jk.2 * (star U *ᵥ b) jk.2

/-- the Bohr frequencies `E_j - E_k` -/
def lfam (E : QAlgorithms.Qubits (n * q) → ℝ) :
    QAlgorithms.Qubits (n * q) × QAlgorithms.Qubits (n * q) → ℝ :=
  fun jk => E jk.1 - E jk.2

lemma conj_mulVec (U M : Op n q) (b : QAlgorithms.Qubits (n * q) → ℂ) (y) :
    ((U * M * star U) *ᵥ b) y = ∑ j, ∑ k, U y j * M j k * (star U *ᵥ b) k := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

lemma Fv_apply (σ s : ℝ) {ι : Type*} [Fintype ι] (c : ι → QAlgorithms.Qubits (n * q) → ℂ)
    (l : ι → ℝ) (ω : ℝ) (y) : Fv σ s c l ω y = ∑ m, kern σ s (ω - l m) * c m y := by
  simp [Fv, Finset.sum_apply]

lemma Tv_apply {ι : Type*} [Fintype ι] (c : ι → QAlgorithms.Qubits (n * q) → ℂ)
    (l : ι → ℝ) (u : ℝ) (y) : Tv c l u y = ∑ m, Complex.exp (Complex.I * u * l m) * c m y := by
  simp [Tv, Finset.sum_apply]

lemma oftT_vec (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω t : ℝ)
    (b : QAlgorithms.Qubits (n * q) → ℂ) :
    oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t *ᵥ b =
      Complex.exp (Complex.I * ω * t) • Fv σ t (cfam U A b) (lfam E) ω := by
  rw [oftT_eig U hU hU' E A σ hσ]
  funext y
  rw [conj_mulVec, Pi.smul_apply, Fv_apply, smul_eq_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [cfam, lfam, kern, dgp, dgm, diag_sandwich_apply, Dm, Matrix.of_apply]
  have e : Complex.exp (Complex.I * t * E j) * Complex.exp (-(Complex.I * t) * E k) =
      Complex.exp (Complex.I * ω * t) *
        Complex.exp (-(Complex.I * ((ω - (E j - E k) : ℝ) : ℂ) * t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc U y j * (Complex.exp (Complex.I * t * E j) *
        ((star U * A * U) j k * (gh σ (ω - (E j - E k)) : ℂ)) *
        Complex.exp (-(Complex.I * t) * E k)) * (star U *ᵥ b) k
      = (Complex.exp (Complex.I * t * E j) * Complex.exp (-(Complex.I * t) * E k)) *
        (gh σ (ω - (E j - E k)) : ℂ) * (U y j * (star U * A * U) j k * (star U *ᵥ b) k) := by ring
    _ = _ := by rw [e]; ring

lemma oft_vec (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω : ℝ)
    (b : QAlgorithms.Qubits (n * q) → ℂ) :
    oft (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω *ᵥ b =
      Fv σ 0 (cfam U A b) (lfam E) ω := by
  rw [oft_eig U hU hU' E A σ hσ]
  funext y
  rw [conj_mulVec, Fv_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [cfam, lfam, kern, Dm, Matrix.of_apply, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, one_mul]
  ring

lemma heis_vec (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (u : ℝ)
    (b : QAlgorithms.Qubits (n * q) → ℂ) :
    heis (U * diagonal (fun j => (E j : ℂ)) * star U) u A *ᵥ b = Tv (cfam U A b) (lfam E) u := by
  rw [heis_eq U hU hU' E]
  funext y
  rw [conj_mulVec, Tv_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [cfam, lfam, diag_sandwich_apply]
  have e : Complex.exp (Complex.I * u * E j) * Complex.exp (-(Complex.I * u) * E k) =
      Complex.exp (Complex.I * u * ((E j - E k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc U y j * (Complex.exp (Complex.I * u * E j) * (star U * A * U) j k *
        Complex.exp (-(Complex.I * u) * E k)) * (star U *ᵥ b) k
      = (Complex.exp (Complex.I * u * E j) * Complex.exp (-(Complex.I * u) * E k)) *
        (U y j * (star U * A * U) j k * (star U *ᵥ b) k) := by ring
    _ = _ := by rw [e]

end Families

section L2
open MeasureTheory

lemma ip_self_real (v : QAlgorithms.Qubits (n * q) → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) :=
  (vn_sq_eq_inner v).symm

lemma re_integral_eq {g : ℝ → ℝ} {F : ℝ → ℂ} (hF : ∀ x, F x = (g x : ℂ)) :
    ∫ x, g x = (∫ x, F x).re := by
  simp_rw [hF]; rw [integral_complex_ofReal, Complex.ofReal_re]

lemma integrable_of_complex {g : ℝ → ℝ} {F : ℝ → ℂ} (hF : ∀ x, F x = (g x : ℂ))
    (h : Integrable F) : Integrable g := by
  have := h.re
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hF, RCLike.re_to_complex, Complex.ofReal_re]

/-- `L²` identity for a Gaussian-filtered family -/
lemma famL2 (σ s : ℝ) (hσ : 0 < σ) {ι : Type*} [Fintype ι]
    (c : ι → QAlgorithms.Qubits (n * q) → ℂ) (l : ι → ℝ) :
    Integrable (fun ω : ℝ => vn (Fv σ s c l ω) ^ 2) ∧
    Integrable (fun u : ℝ => filterF σ (u - s) * filterF σ (u - s) * vn (Tv c l u) ^ 2) ∧
    ∫ ω : ℝ, vn (Fv σ s c l ω) ^ 2 =
      ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * vn (Tv c l u) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := planch σ s s hσ c l c l
  have eL : ∀ ω, star (Fv σ s c l ω) ⬝ᵥ Fv σ s c l ω = ((vn (Fv σ s c l ω) ^ 2 : ℝ) : ℂ) :=
    fun ω => ip_self_real _
  have eR : ∀ u : ℝ, ((filterF σ (u - s) * filterF σ (u - s) : ℝ) : ℂ) *
      (star (Tv c l u) ⬝ᵥ Tv c l u) =
      ((filterF σ (u - s) * filterF σ (u - s) * vn (Tv c l u) ^ 2 : ℝ) : ℂ) := by
    intro u; rw [ip_self_real]; push_cast; ring
  refine ⟨integrable_of_complex eL h1, integrable_of_complex eR h2, ?_⟩
  rw [re_integral_eq eL, re_integral_eq eR, h3]

/-- `L²` identity for the difference kernel `k_t - k_{-t}` -/
lemma famL2d (σ t : ℝ) (hσ : 0 < σ) {ι : Type*} [Fintype ι]
    (c : ι → QAlgorithms.Qubits (n * q) → ℂ) (l : ι → ℝ) :
    Integrable (fun ω : ℝ => vn (Fv σ t c l ω - Fv σ (-t) c l ω) ^ 2) ∧
    Integrable (fun u : ℝ => (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * vn (Tv c l u) ^ 2) ∧
    ∫ ω : ℝ, vn (Fv σ t c l ω - Fv σ (-t) c l ω) ^ 2 =
      ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * vn (Tv c l u) ^ 2 := by
  obtain ⟨a1, b1, c1⟩ := planch σ t t hσ c l c l
  obtain ⟨a2, b2, c2⟩ := planch σ t (-t) hσ c l c l
  obtain ⟨a3, b3, c3⟩ := planch σ (-t) t hσ c l c l
  obtain ⟨a4, b4, c4⟩ := planch σ (-t) (-t) hσ c l c l
  have eL : ∀ ω, star (Fv σ t c l ω - Fv σ (-t) c l ω) ⬝ᵥ (Fv σ t c l ω - Fv σ (-t) c l ω) =
      ((vn (Fv σ t c l ω - Fv σ (-t) c l ω) ^ 2 : ℝ) : ℂ) := fun ω => ip_self_real _
  have eL' : ∀ ω, star (Fv σ t c l ω - Fv σ (-t) c l ω) ⬝ᵥ (Fv σ t c l ω - Fv σ (-t) c l ω) =
      (star (Fv σ t c l ω) ⬝ᵥ Fv σ t c l ω - star (Fv σ t c l ω) ⬝ᵥ Fv σ (-t) c l ω) -
      (star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ t c l ω - star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ (-t) c l ω) := by
    intro ω
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have eR : ∀ u : ℝ, ((filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * vn (Tv c l u) ^ 2 : ℝ) =
      (((filterF σ (u - t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u)) -
      (((filterF σ (u - -t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - -t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u)) := by
    intro u; rw [ip_self_real]; push_cast; ring
  have iL : Integrable (fun ω : ℝ =>
      (star (Fv σ t c l ω) ⬝ᵥ Fv σ t c l ω - star (Fv σ t c l ω) ⬝ᵥ Fv σ (-t) c l ω) -
      (star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ t c l ω - star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ (-t) c l ω)) :=
    (a1.sub a2).sub (a3.sub a4)
  have iR : Integrable (fun u : ℝ =>
      (((filterF σ (u - t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u)) -
      (((filterF σ (u - -t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - -t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u))) :=
    (b1.sub b2).sub (b3.sub b4)
  have eL2 : ∀ ω, (fun ω => (star (Fv σ t c l ω) ⬝ᵥ Fv σ t c l ω -
      star (Fv σ t c l ω) ⬝ᵥ Fv σ (-t) c l ω) -
      (star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ t c l ω - star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ (-t) c l ω)) ω =
      ((vn (Fv σ t c l ω - Fv σ (-t) c l ω) ^ 2 : ℝ) : ℂ) := fun ω => by
    simp only; rw [← eL', eL]
  refine ⟨integrable_of_complex eL2 iL, integrable_of_complex (fun u => (eR u).symm) iR, ?_⟩
  rw [re_integral_eq eL2, re_integral_eq (fun u => (eR u).symm)]
  congr 1
  have i12 : Integrable (fun ω : ℝ => star (Fv σ t c l ω) ⬝ᵥ Fv σ t c l ω -
      star (Fv σ t c l ω) ⬝ᵥ Fv σ (-t) c l ω) := a1.sub a2
  have i34 : Integrable (fun ω : ℝ => star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ t c l ω -
      star (Fv σ (-t) c l ω) ⬝ᵥ Fv σ (-t) c l ω) := a3.sub a4
  have j12 : Integrable (fun u : ℝ =>
      ((filterF σ (u - t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u)) :=
    b1.sub b2
  have j34 : Integrable (fun u : ℝ =>
      ((filterF σ (u - -t) * filterF σ (u - t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u) -
        ((filterF σ (u - -t) * filterF σ (u - -t) : ℝ) : ℂ) * (star (Tv c l u) ⬝ᵥ Tv c l u)) :=
    b3.sub b4
  rw [integral_sub i12 i34, integral_sub a1 a2, integral_sub a3 a4,
    integral_sub j12 j34, integral_sub b1 b2, integral_sub b3 b4, c1, c2, c3, c4]

end L2

section TimeBounds
open MeasureTheory

variable {g : ℝ → ℝ}

lemma tb_const (σ s B : ℝ) (hσ : 0 < σ) (hg : ∀ u, 0 ≤ g u) (hgB : ∀ u, g u ≤ B) :
    ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * g u ^ 2 ≤ B ^ 2 := by
  have hB : 0 ≤ B := (hg 0).trans (hgB 0)
  calc ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * g u ^ 2
      ≤ ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * B ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
          ((fprod_integrable σ s s hσ).mul_const _) (Filter.Eventually.of_forall fun u => ?_)
        · have := hg u; unfold filterF; positivity
        · have h1 : 0 ≤ filterF σ (u - s) * filterF σ (u - s) := by unfold filterF; positivity
          have h2 : g u ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hg u) (hgB u) 2
          exact mul_le_mul_of_nonneg_left h2 h1
    _ = B ^ 2 := by
        rw [integral_mul_const, fprod_integral σ s s hσ]; simp

lemma tb_lin (σ s D : ℝ) (hσ : 0 < σ) (_hD : 0 ≤ D) (hg : ∀ u, 0 ≤ g u)
    (hgB : ∀ u, g u ≤ 2 * |u| * D) :
    ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * g u ^ 2 ≤
      (2 * D) ^ 2 * (s ^ 2 + 1 / (4 * σ ^ 2)) := by
  calc ∫ u : ℝ, filterF σ (u - s) * filterF σ (u - s) * g u ^ 2
      ≤ ∫ u : ℝ, (2 * D) ^ 2 * (filterF σ (u - s) * filterF σ (u - s) * u ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
          ((fprod_mom2_integrable σ s s hσ).const_mul _) (Filter.Eventually.of_forall fun u => ?_)
        · have := hg u; unfold filterF; positivity
        · have h1 : 0 ≤ filterF σ (u - s) * filterF σ (u - s) := by unfold filterF; positivity
          have h2 : g u ^ 2 ≤ (2 * D) ^ 2 * u ^ 2 := by
            have := pow_le_pow_left₀ (hg u) (hgB u) 2
            calc g u ^ 2 ≤ (2 * |u| * D) ^ 2 := this
              _ = (2 * D) ^ 2 * u ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
          calc filterF σ (u - s) * filterF σ (u - s) * g u ^ 2
              ≤ filterF σ (u - s) * filterF σ (u - s) * ((2 * D) ^ 2 * u ^ 2) :=
                mul_le_mul_of_nonneg_left h2 h1
            _ = _ := by ring
    _ = (2 * D) ^ 2 * (s ^ 2 + 1 / (4 * σ ^ 2)) := by
        rw [integral_const_mul, fprod_mom2 σ s s hσ]
        simp

lemma one_sub_exp_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x); linarith

lemma dfilter_sq (σ t u : ℝ) : (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 =
    filterF σ (u - t) * filterF σ (u - t) - 2 * (filterF σ (u - t) * filterF σ (u - -t)) +
      filterF σ (u - -t) * filterF σ (u - -t) := by ring

lemma tb_const_d (σ t B : ℝ) (hσ : 0 < σ) (hg : ∀ u, 0 ≤ g u) (hgB : ∀ u, g u ≤ B) :
    ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * g u ^ 2 ≤ B ^ 2 * (4 * σ ^ 2 * t ^ 2) := by
  have hB : 0 ≤ B := (hg 0).trans (hgB 0)
  have hint : Integrable (fun u : ℝ => (filterF σ (u - t) - filterF σ (u - -t)) ^ 2) := by
    simp_rw [dfilter_sq]
    exact ((fprod_integrable σ t t hσ).sub ((fprod_integrable σ t (-t) hσ).const_mul 2)).add
      (fprod_integrable σ (-t) (-t) hσ)
  calc ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * g u ^ 2
      ≤ ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * B ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
          (hint.mul_const _) (Filter.Eventually.of_forall fun u => ?_)
        · positivity
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg u) (hgB u) 2) (sq_nonneg _)
    _ = B ^ 2 * (2 - 2 * Real.exp (-(σ ^ 2 * (t - -t) ^ 2 / 2))) := by
        rw [integral_mul_const]
        simp_rw [dfilter_sq]
        have iC : Integrable (fun u : ℝ => 2 * (filterF σ (u - t) * filterF σ (u - -t))) :=
          (fprod_integrable σ t (-t) hσ).const_mul 2
        have iA : Integrable (fun u : ℝ => filterF σ (u - t) * filterF σ (u - t) -
            2 * (filterF σ (u - t) * filterF σ (u - -t))) := (fprod_integrable σ t t hσ).sub iC
        rw [integral_add iA (fprod_integrable σ (-t) (-t) hσ),
          integral_sub (fprod_integrable σ t t hσ) iC, integral_const_mul,
          fprod_integral σ t t hσ, fprod_integral σ t (-t) hσ, fprod_integral σ (-t) (-t) hσ]
        simp; ring
    _ ≤ B ^ 2 * (4 * σ ^ 2 * t ^ 2) := by
        gcongr
        have := one_sub_exp_le (σ ^ 2 * (t - -t) ^ 2 / 2)
        nlinarith

lemma tb_lin_d (σ t D : ℝ) (hσ : 0 < σ) (hD : 0 ≤ D) (hg : ∀ u, 0 ≤ g u)
    (hgB : ∀ u, g u ≤ 2 * |u| * D) :
    ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * g u ^ 2 ≤ (2 * D) ^ 2 * (3 * t ^ 2) := by
  have hint : Integrable (fun u : ℝ => (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * u ^ 2) := by
    have e : ∀ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * u ^ 2 =
        filterF σ (u - t) * filterF σ (u - t) * u ^ 2 -
          2 * (filterF σ (u - t) * filterF σ (u - -t) * u ^ 2) +
          filterF σ (u - -t) * filterF σ (u - -t) * u ^ 2 := by intro u; ring
    simp_rw [e]
    exact ((fprod_mom2_integrable σ t t hσ).sub ((fprod_mom2_integrable σ t (-t) hσ).const_mul 2)).add
      (fprod_mom2_integrable σ (-t) (-t) hσ)
  calc ∫ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * g u ^ 2
      ≤ ∫ u : ℝ, (2 * D) ^ 2 * ((filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * u ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
          (hint.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
        · positivity
        · have h2 : g u ^ 2 ≤ (2 * D) ^ 2 * u ^ 2 := by
            have := pow_le_pow_left₀ (hg u) (hgB u) 2
            calc g u ^ 2 ≤ (2 * |u| * D) ^ 2 := this
              _ = (2 * D) ^ 2 * u ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
          calc (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * g u ^ 2
              ≤ (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * ((2 * D) ^ 2 * u ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            _ = _ := by ring
    _ = (2 * D) ^ 2 * (2 * t ^ 2 + (1 - Real.exp (-(σ ^ 2 * (t - -t) ^ 2 / 2))) / (2 * σ ^ 2)) := by
        rw [integral_const_mul]
        congr 1
        have e : ∀ u : ℝ, (filterF σ (u - t) - filterF σ (u - -t)) ^ 2 * u ^ 2 =
            filterF σ (u - t) * filterF σ (u - t) * u ^ 2 -
              2 * (filterF σ (u - t) * filterF σ (u - -t) * u ^ 2) +
              filterF σ (u - -t) * filterF σ (u - -t) * u ^ 2 := by intro u; ring
        simp_rw [e]
        have iC : Integrable (fun u : ℝ => 2 * (filterF σ (u - t) * filterF σ (u - -t) * u ^ 2)) :=
          (fprod_mom2_integrable σ t (-t) hσ).const_mul 2
        have iA : Integrable (fun u : ℝ => filterF σ (u - t) * filterF σ (u - t) * u ^ 2 -
            2 * (filterF σ (u - t) * filterF σ (u - -t) * u ^ 2)) :=
          (fprod_mom2_integrable σ t t hσ).sub iC
        rw [integral_add iA (fprod_mom2_integrable σ (-t) (-t) hσ),
          integral_sub (fprod_mom2_integrable σ t t hσ) iC, integral_const_mul,
          fprod_mom2 σ t t hσ, fprod_mom2 σ t (-t) hσ, fprod_mom2 σ (-t) (-t) hσ]
        have hσ2 : σ ^ 2 ≠ 0 := by positivity
        simp
        field_simp
        ring
    _ ≤ (2 * D) ^ 2 * (3 * t ^ 2) := by
        gcongr
        have h1 := one_sub_exp_le (σ ^ 2 * (t - -t) ^ 2 / 2)
        have hσ2 : 0 < 2 * σ ^ 2 := by positivity
        have : (1 - Real.exp (-(σ ^ 2 * (t - -t) ^ 2 / 2))) / (2 * σ ^ 2) ≤ t ^ 2 := by
          rw [div_le_iff₀ hσ2]; nlinarith
        linarith

end TimeBounds

section CS
open MeasureTheory

lemma amgm_conclude (I X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ lam : ℝ, 0 < lam → 2 * I ≤ lam * X ^ 2 + Y ^ 2 / lam) : I ≤ X * Y := by
  apply le_of_forall_pos_le_add
  intro e he
  set ε := min 1 (e / (X + Y + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ e / (X + Y + 1) := min_le_right _ _
  have key := h ((Y + ε) / (X + ε)) (by positivity)
  have hXe : 0 < X + ε := by linarith
  have hYe : 0 < Y + ε := by linarith
  have hx2 : X ^ 2 ≤ (X + ε) ^ 2 := by nlinarith
  have hy2 : Y ^ 2 ≤ (Y + ε) ^ 2 := by nlinarith
  have b1 : (Y + ε) / (X + ε) * X ^ 2 ≤ (Y + ε) * (X + ε) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hXe]
    nlinarith [mul_le_mul_of_nonneg_left hx2 hYe.le]
  have b2 : Y ^ 2 / ((Y + ε) / (X + ε)) ≤ (Y + ε) * (X + ε) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hYe]
    nlinarith [mul_le_mul_of_nonneg_left hy2 hXe.le]
  have b3 : (Y + ε) * (X + ε) ≤ X * Y + e := by
    have : ε * (X + Y + 1) ≤ e := by
      rw [le_div_iff₀ (by positivity)] at hε2; linarith
    nlinarith
  linarith

/-- Cauchy–Schwarz for integrals of nonnegative functions -/
lemma cs_int {x y : ℝ → ℝ} (_hx : ∀ ω, 0 ≤ x ω) (_hy : ∀ ω, 0 ≤ y ω)
    (hx2 : Integrable (fun ω => x ω ^ 2)) (hy2 : Integrable (fun ω => y ω ^ 2))
    (hxy : Integrable (fun ω => x ω * y ω)) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hbx : ∫ ω, x ω ^ 2 ≤ X ^ 2) (hby : ∫ ω, y ω ^ 2 ≤ Y ^ 2) :
    ∫ ω, x ω * y ω ≤ X * Y := by
  apply amgm_conclude _ X Y hX hY
  intro lam hlam
  have hpt : ∀ ω, 2 * (x ω * y ω) ≤ lam * x ω ^ 2 + y ω ^ 2 / lam := by
    intro ω
    rw [show lam * x ω ^ 2 + y ω ^ 2 / lam = (lam * x ω - y ω) ^ 2 / lam + 2 * (x ω * y ω) by
      field_simp; ring]
    have : 0 ≤ (lam * x ω - y ω) ^ 2 / lam := by positivity
    linarith
  have h1 : ∫ ω, 2 * (x ω * y ω) ≤ ∫ ω, (lam * x ω ^ 2 + y ω ^ 2 / lam) :=
    integral_mono (hxy.const_mul 2) ((hx2.const_mul lam).add (hy2.div_const lam)) hpt
  rw [integral_const_mul, integral_add (hx2.const_mul lam) (hy2.div_const lam),
    integral_const_mul, integral_div] at h1
  have h2 : lam * ∫ ω, x ω ^ 2 ≤ lam * X ^ 2 := mul_le_mul_of_nonneg_left hbx hlam.le
  have h3 : (∫ ω, y ω ^ 2) / lam ≤ Y ^ 2 / lam := div_le_div_of_nonneg_right hby hlam.le
  linarith

/-- integrability of a product of norms of continuous `L²` vector functions -/
lemma vn_prod_integrable {F F' : ℝ → QAlgorithms.Qubits (n * q) → ℂ}
    (hF : Continuous F) (hF' : Continuous F')
    (h2 : Integrable (fun ω => vn (F ω) ^ 2)) (h2' : Integrable (fun ω => vn (F' ω) ^ 2)) :
    Integrable (fun ω => vn (F ω) * vn (F' ω)) := by
  have hc : Continuous (fun ω => vn (F ω) * vn (F' ω)) := by
    unfold vn
    exact ((continuous_norm.comp ((EuclideanSpace.equiv _ ℂ).symm.continuous.comp hF)).mul
      (continuous_norm.comp ((EuclideanSpace.equiv _ ℂ).symm.continuous.comp hF')))
  refine Integrable.mono' ((h2.add h2').div_const 2) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (vn_nonneg _) (vn_nonneg _))]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (vn (F ω) - vn (F' ω))]

lemma Fv_continuous (σ s : ℝ) {ι : Type*} [Fintype ι] (c : ι → QAlgorithms.Qubits (n * q) → ℂ)
    (l : ι → ℝ) : Continuous (Fv σ s c l) := by
  have e : Fv σ s c l = fun ω : ℝ => ∑ m, kern σ s (ω - l m) • c m := rfl
  rw [e]
  refine continuous_finsetSum _ (fun m _ => ?_)
  refine Continuous.smul (f := fun ω : ℝ => kern σ s (ω - l m)) ?_ continuous_const
  unfold kern
  exact (Complex.continuous_exp.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp ((gh_cont σ).comp (by fun_prop)))

end CS

section Bounds
open MeasureTheory

/-- an eigen-decomposition of a Hermitian operator -/
structure EigD (K : Op n q) where
  U : Op n q
  E : QAlgorithms.Qubits (n * q) → ℝ
  hU : star U * U = 1
  hU' : U * star U = 1
  hK : K = U * diagonal (fun j => (E j : ℂ)) * star U

variable {H G : Op n q}

lemma Fv_elim (σ s : ℝ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c1 : ι → QAlgorithms.Qubits (n * q) → ℂ) (l1 : ι → ℝ)
    (c2 : ι' → QAlgorithms.Qubits (n * q) → ℂ) (l2 : ι' → ℝ) (ω : ℝ) :
    Fv σ s (Sum.elim c1 (fun m => -c2 m)) (Sum.elim l1 l2) ω = Fv σ s c1 l1 ω - Fv σ s c2 l2 ω := by
  unfold Fv
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma Tv_elim {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c1 : ι → QAlgorithms.Qubits (n * q) → ℂ) (l1 : ι → ℝ)
    (c2 : ι' → QAlgorithms.Qubits (n * q) → ℂ) (l2 : ι' → ℝ) (u : ℝ) :
    Tv (Sum.elim c1 (fun m => -c2 m)) (Sum.elim l1 l2) u = Tv c1 l1 u - Tv c2 l2 u := by
  unfold Tv
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- the difference family of `a` for `H` and `G` -/
noncomputable def cdiff (dH : EigD H) (dG : EigD G) (A : Op n q) (a : QAlgorithms.Qubits (n * q) → ℂ) :=
  Sum.elim (cfam dH.U A a) (fun m => -(cfam dG.U A a m))

noncomputable def ldiff (dH : EigD H) (dG : EigD G) := Sum.elim (lfam dH.E) (lfam dG.E)

lemma Tv_fam_bound (dK : EigD H) (hH : H.IsHermitian) (A : Op n q)
    (b : QAlgorithms.Qubits (n * q) → ℂ) (u : ℝ) :
    vn (Tv (cfam dK.U A b) (lfam dK.E) u) ≤ ‖A‖ * vn b := by
  rw [← heis_vec dK.U dK.hU dK.hU' dK.E A u b, ← dK.hK]
  exact (vn_mulVec _ _).trans (mul_le_mul_of_nonneg_right (heis_norm H hH u A) (vn_nonneg _))

lemma Tv_diff_bound (dH : EigD H) (dG : EigD G) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (A : Op n q) (a : QAlgorithms.Qubits (n * q) → ℂ) (u : ℝ) :
    vn (Tv (cdiff dH dG A a) (ldiff dH dG) u) ≤ 2 * |u| * (‖H - G‖ * ‖A‖ * vn a) := by
  unfold cdiff ldiff
  rw [Tv_elim, ← heis_vec dH.U dH.hU dH.hU' dH.E A u a, ← heis_vec dG.U dG.hU dG.hU' dG.E A u a,
    ← dH.hK, ← dG.hK, ← Matrix.sub_mulVec]
  refine (vn_mulVec _ _).trans ?_
  have := heis_diff_norm H G hH hG u A
  calc ‖heis H u A - heis G u A‖ * vn a ≤ (2 * |u| * ‖H - G‖ * ‖A‖) * vn a :=
        mul_le_mul_of_nonneg_right this (vn_nonneg _)
    _ = _ := by ring

lemma L2_fam (σ s : ℝ) (hσ : 0 < σ) (dK : EigD H) (hH : H.IsHermitian) (A : Op n q)
    (b : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (fun ω => vn (Fv σ s (cfam dK.U A b) (lfam dK.E) ω) ^ 2) ∧
    ∫ ω, vn (Fv σ s (cfam dK.U A b) (lfam dK.E) ω) ^ 2 ≤ (‖A‖ * vn b) ^ 2 := by
  obtain ⟨h1, _, h3⟩ := famL2 σ s hσ (cfam dK.U A b) (lfam dK.E)
  refine ⟨h1, ?_⟩
  rw [h3]
  exact tb_const σ s _ hσ (fun u => vn_nonneg _) (fun u => Tv_fam_bound dK hH A b u)

lemma L2_diff (σ s : ℝ) (hσ : 0 < σ) (dH : EigD H) (dG : EigD G) (hH : H.IsHermitian)
    (hG : G.IsHermitian) (A : Op n q) (a : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (fun ω => vn (Fv σ s (cdiff dH dG A a) (ldiff dH dG) ω) ^ 2) ∧
    ∫ ω, vn (Fv σ s (cdiff dH dG A a) (ldiff dH dG) ω) ^ 2 ≤
      (2 * (‖H - G‖ * ‖A‖ * vn a)) ^ 2 * (s ^ 2 + 1 / (4 * σ ^ 2)) := by
  obtain ⟨h1, _, h3⟩ := famL2 σ s hσ (cdiff dH dG A a) (ldiff dH dG)
  refine ⟨h1, ?_⟩
  rw [h3]
  exact tb_lin σ s _ hσ (by have := vn_nonneg a; positivity) (fun u => vn_nonneg _)
    (fun u => Tv_diff_bound dH dG hH hG A a u)

lemma L2d_fam (σ t : ℝ) (hσ : 0 < σ) (dK : EigD H) (hH : H.IsHermitian) (A : Op n q)
    (b : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (fun ω => vn (Fv σ t (cfam dK.U A b) (lfam dK.E) ω -
      Fv σ (-t) (cfam dK.U A b) (lfam dK.E) ω) ^ 2) ∧
    ∫ ω, vn (Fv σ t (cfam dK.U A b) (lfam dK.E) ω - Fv σ (-t) (cfam dK.U A b) (lfam dK.E) ω) ^ 2
      ≤ (‖A‖ * vn b) ^ 2 * (4 * σ ^ 2 * t ^ 2) := by
  obtain ⟨h1, _, h3⟩ := famL2d σ t hσ (cfam dK.U A b) (lfam dK.E)
  refine ⟨h1, ?_⟩
  rw [h3]
  exact tb_const_d σ t _ hσ (fun u => vn_nonneg _) (fun u => Tv_fam_bound dK hH A b u)

lemma L2d_diff (σ t : ℝ) (hσ : 0 < σ) (dH : EigD H) (dG : EigD G) (hH : H.IsHermitian)
    (hG : G.IsHermitian) (A : Op n q) (a : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (fun ω => vn (Fv σ t (cdiff dH dG A a) (ldiff dH dG) ω -
      Fv σ (-t) (cdiff dH dG A a) (ldiff dH dG) ω) ^ 2) ∧
    ∫ ω, vn (Fv σ t (cdiff dH dG A a) (ldiff dH dG) ω -
      Fv σ (-t) (cdiff dH dG A a) (ldiff dH dG) ω) ^ 2 ≤
      (2 * (‖H - G‖ * ‖A‖ * vn a)) ^ 2 * (3 * t ^ 2) := by
  obtain ⟨h1, _, h3⟩ := famL2d σ t hσ (cdiff dH dG A a) (ldiff dH dG)
  refine ⟨h1, ?_⟩
  rw [h3]
  exact tb_lin_d σ t _ hσ (by have := vn_nonneg a; positivity) (fun u => vn_nonneg _)
    (fun u => Tv_diff_bound dH dG hH hG A a u)

end Bounds

section DisBound
open MeasureTheory

variable {H G : Op n q}

lemma ip_diff_bound (P : Op n q) (x1 y1 x2 y2 : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖star x1 ⬝ᵥ (P *ᵥ y1) - star x2 ⬝ᵥ (P *ᵥ y2)‖ ≤
      ‖P‖ * (vn (x1 - x2) * vn y1 + vn x2 * vn (y1 - y2)) := by
  have e : star x1 ⬝ᵥ (P *ᵥ y1) - star x2 ⬝ᵥ (P *ᵥ y2) =
      star (x1 - x2) ⬝ᵥ (P *ᵥ y1) + star x2 ⬝ᵥ (P *ᵥ (y1 - y2)) := by
    rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]; ring
  rw [e]
  calc _ ≤ ‖star (x1 - x2) ⬝ᵥ (P *ᵥ y1)‖ + ‖star x2 ⬝ᵥ (P *ᵥ (y1 - y2))‖ := norm_add_le _ _
    _ ≤ vn (x1 - x2) * vn (P *ᵥ y1) + vn x2 * vn (P *ᵥ (y1 - y2)) :=
        add_le_add (inner_le _ _) (inner_le _ _)
    _ ≤ vn (x1 - x2) * (‖P‖ * vn y1) + vn x2 * (‖P‖ * vn (y1 - y2)) := by
        gcongr
        · exact vn_nonneg _
        · exact vn_mulVec _ _
        · exact vn_nonneg _
        · exact vn_mulVec _ _
    _ = _ := by ring

lemma pt_bound (g : ℝ) (hg : |g| ≤ 1) (P : Op n q)
    (x1 y1 x2 y2 dx dy : QAlgorithms.Qubits (n * q) → ℂ) (hdx : x1 - x2 = dx)
    (hdy : y1 - y2 = dy) :
    ‖(g : ℂ) * (star x1 ⬝ᵥ (P *ᵥ y1) - star x2 ⬝ᵥ (P *ᵥ y2))‖ ≤
      ‖P‖ * (vn dx * vn y1 + vn x2 * vn dy) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb := ip_diff_bound P x1 y1 x2 y2
  rw [hdx, hdy] at hb
  calc |g| * ‖star x1 ⬝ᵥ (P *ᵥ y1) - star x2 ⬝ᵥ (P *ᵥ y2)‖
      ≤ 1 * (‖P‖ * (vn dx * vn y1 + vn x2 * vn dy)) :=
        mul_le_mul hg hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **dissipative bound** -/
lemma dis_bound (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (dH : EigD H) (dG : EigD G)
    (hH : H.IsHermitian) (hG : G.IsHermitian) (A P : Op n q)
    (a b : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖∫ ω, ((gammaM β σ ω : ℝ) : ℂ) *
        (star (Fv σ 0 (cfam dH.U A a) (lfam dH.E) ω) ⬝ᵥ (P *ᵥ Fv σ 0 (cfam dH.U A b) (lfam dH.E) ω) -
          star (Fv σ 0 (cfam dG.U A a) (lfam dG.E) ω) ⬝ᵥ (P *ᵥ Fv σ 0 (cfam dG.U A b) (lfam dG.E) ω))‖
      ≤ ‖P‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn a * vn b) / σ) := by
  set FHa := Fv σ 0 (cfam dH.U A a) (lfam dH.E)
  set FHb := Fv σ 0 (cfam dH.U A b) (lfam dH.E)
  set FGa := Fv σ 0 (cfam dG.U A a) (lfam dG.E)
  set FGb := Fv σ 0 (cfam dG.U A b) (lfam dG.E)
  set Fda := Fv σ 0 (cdiff dH dG A a) (ldiff dH dG)
  set Fdb := Fv σ 0 (cdiff dH dG A b) (ldiff dH dG)
  have hda : ∀ ω, FHa ω - FGa ω = Fda ω := fun ω => (Fv_elim σ 0 _ _ _ _ ω).symm
  have hdb : ∀ ω, FHb ω - FGb ω = Fdb ω := fun ω => (Fv_elim σ 0 _ _ _ _ ω).symm
  obtain ⟨iHb, bHb⟩ := L2_fam σ 0 hσ dH hH A b
  obtain ⟨iGa, bGa⟩ := L2_fam σ 0 hσ dG hG A a
  obtain ⟨ida, bda⟩ := L2_diff σ 0 hσ dH dG hH hG A a
  obtain ⟨idb, bdb⟩ := L2_diff σ 0 hσ dH dG hH hG A b
  have cHb := Fv_continuous σ 0 (cfam dH.U A b) (lfam dH.E)
  have cGa := Fv_continuous σ 0 (cfam dG.U A a) (lfam dG.E)
  have cda := Fv_continuous σ 0 (cdiff dH dG A a) (ldiff dH dG)
  have cdb := Fv_continuous σ 0 (cdiff dH dG A b) (ldiff dH dG)
  have i1 := vn_prod_integrable cda cHb ida iHb
  have i2 := vn_prod_integrable cGa cdb iGa idb
  set Da := ‖H - G‖ * ‖A‖ * vn a
  set Db := ‖H - G‖ * ‖A‖ * vn b
  have hDa : 0 ≤ Da := by have := vn_nonneg a; positivity
  have hDb : 0 ≤ Db := by have := vn_nonneg b; positivity
  have e1 : (2 * Da) ^ 2 * ((0 : ℝ) ^ 2 + 1 / (4 * σ ^ 2)) = (Da / σ) ^ 2 := by
    field_simp; ring
  have e2 : (2 * Db) ^ 2 * ((0 : ℝ) ^ 2 + 1 / (4 * σ ^ 2)) = (Db / σ) ^ 2 := by
    field_simp; ring
  have cs1 := cs_int (fun ω => vn_nonneg (Fda ω)) (fun ω => vn_nonneg (FHb ω)) ida iHb i1
    (Da / σ) (‖A‖ * vn b) (by positivity) (by have := vn_nonneg b; positivity) (by rw [← e1]; exact bda) bHb
  have cs2 := cs_int (fun ω => vn_nonneg (FGa ω)) (fun ω => vn_nonneg (Fdb ω)) iGa idb i2
    (‖A‖ * vn a) (Db / σ) (by have := vn_nonneg a; positivity) (by positivity) bGa (by rw [← e2]; exact bdb)
  calc _ ≤ ∫ ω, ‖((gammaM β σ ω : ℝ) : ℂ) *
        (star (FHa ω) ⬝ᵥ (P *ᵥ FHb ω) - star (FGa ω) ⬝ᵥ (P *ᵥ FGb ω))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖P‖ * (vn (Fda ω) * vn (FHb ω) + vn (FGa ω) * vn (Fdb ω)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
          ((i1.add i2).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
        exact pt_bound _ (gammaM_le_one β σ ω hβ) P _ _ _ _ _ _ (hda ω) (hdb ω)
    _ = ‖P‖ * ((∫ ω, vn (Fda ω) * vn (FHb ω)) + (∫ ω, vn (FGa ω) * vn (Fdb ω))) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ ‖P‖ * (Da / σ * (‖A‖ * vn b) + ‖A‖ * vn a * (Db / σ)) := by
        gcongr
    _ = _ := by
        rw [show Da = ‖H - G‖ * ‖A‖ * vn a from rfl, show Db = ‖H - G‖ * ‖A‖ * vn b from rfl]
        field_simp
        ring

end DisBound

section CohBound
open MeasureTheory

variable {H G : Op n q}

lemma coh_pt_id (hp hm gp gm Hp Hm Gp Gm : QAlgorithms.Qubits (n * q) → ℂ) :
    star hp ⬝ᵥ Hp - star hm ⬝ᵥ Hm - (star gp ⬝ᵥ Gp - star gm ⬝ᵥ Gm) =
      star ((hp - hm) - (gp - gm)) ⬝ᵥ Hp + star (gp - gm) ⬝ᵥ (Hp - Gp) +
        star (hm - gm) ⬝ᵥ (Hp - Hm) + star gm ⬝ᵥ ((Hp - Hm) - (Gp - Gm)) := by
  simp only [star_sub, sub_dotProduct, dotProduct_sub]
  ring

lemma coh_pt_bound (g : ℝ) (hg : |g| ≤ 1)
    (hp hm gp gm Hp Hm Gp Gm : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖(g : ℂ) * (star hp ⬝ᵥ Hp - star hm ⬝ᵥ Hm - (star gp ⬝ᵥ Gp - star gm ⬝ᵥ Gm))‖ ≤
      vn ((hp - hm) - (gp - gm)) * vn Hp + vn (gp - gm) * vn (Hp - Gp) +
        vn (hm - gm) * vn (Hp - Hm) + vn gm * vn ((Hp - Hm) - (Gp - Gm)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coh_pt_id]
  have h0 : ‖star ((hp - hm) - (gp - gm)) ⬝ᵥ Hp + star (gp - gm) ⬝ᵥ (Hp - Gp) +
        star (hm - gm) ⬝ᵥ (Hp - Hm) + star gm ⬝ᵥ ((Hp - Hm) - (Gp - Gm))‖ ≤
      vn ((hp - hm) - (gp - gm)) * vn Hp + vn (gp - gm) * vn (Hp - Gp) +
        vn (hm - gm) * vn (Hp - Hm) + vn gm * vn ((Hp - Hm) - (Gp - Gm)) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (inner_le _ _) (inner_le _ _)))
        (inner_le _ _))) (inner_le _ _))
  calc |g| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h0

/-- `P_K(s) = ∫ γ(ω) ⟨F_s a, F_s b⟩ dω` integrand -/
noncomputable def pInt (σ β s : ℝ) (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ)
    (a b : QAlgorithms.Qubits (n * q) → ℂ) (ω : ℝ) : ℂ :=
  ((gammaM β σ ω : ℝ) : ℂ) *
    (star (Fv σ s (cfam U A a) (lfam E) ω) ⬝ᵥ Fv σ s (cfam U A b) (lfam E) ω)

lemma pInt_integrable (σ β s : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (U A : Op n q)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (a b : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (pInt σ β s U A E a b) := by
  have h := (planch σ s s hσ (cfam U A a) (lfam E) (cfam U A b) (lfam E)).1
  unfold pInt
  refine h.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (Complex.continuous_ofReal.comp (gammaM_cont β σ)).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact gammaM_le_one β σ ω hβ

lemma cs_vn {F F' : ℝ → QAlgorithms.Qubits (n * q) → ℂ} (cF : Continuous F) (cF' : Continuous F')
    (iF : Integrable (fun ω => vn (F ω) ^ 2)) (iF' : Integrable (fun ω => vn (F' ω) ^ 2))
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (bF : ∫ ω, vn (F ω) ^ 2 ≤ X ^ 2)
    (bF' : ∫ ω, vn (F' ω) ^ 2 ≤ Y ^ 2) :
    Integrable (fun ω => vn (F ω) * vn (F' ω)) ∧ ∫ ω, vn (F ω) * vn (F' ω) ≤ X * Y := by
  have j := vn_prod_integrable cF cF' iF iF'
  exact ⟨j, cs_int (fun ω => vn_nonneg _) (fun ω => vn_nonneg _) iF iF' j X Y hX hY bF bF'⟩

lemma coh_abstract (gam : ℝ → ℝ) (hgam : ∀ ω, |gam ω| ≤ 1)
    (hp hm gp gm Hp Hm Gp Gm d1 d2 d3 d4 d5 d6 : ℝ → QAlgorithms.Qubits (n * q) → ℂ)
    (e1 : ∀ ω, (hp ω - hm ω) - (gp ω - gm ω) = d1 ω) (e2 : ∀ ω, gp ω - gm ω = d2 ω)
    (e3 : ∀ ω, Hp ω - Gp ω = d3 ω) (e4 : ∀ ω, hm ω - gm ω = d4 ω)
    (e5 : ∀ ω, Hp ω - Hm ω = d5 ω) (e6 : ∀ ω, (Hp ω - Hm ω) - (Gp ω - Gm ω) = d6 ω)
    (K1 K2 K3 K4 : ℝ)
    (k1 : Integrable (fun ω => vn (d1 ω) * vn (Hp ω)) ∧ ∫ ω, vn (d1 ω) * vn (Hp ω) ≤ K1)
    (k2 : Integrable (fun ω => vn (d2 ω) * vn (d3 ω)) ∧ ∫ ω, vn (d2 ω) * vn (d3 ω) ≤ K2)
    (k3 : Integrable (fun ω => vn (d4 ω) * vn (d5 ω)) ∧ ∫ ω, vn (d4 ω) * vn (d5 ω) ≤ K3)
    (k4 : Integrable (fun ω => vn (gm ω) * vn (d6 ω)) ∧ ∫ ω, vn (gm ω) * vn (d6 ω) ≤ K4) :
    ‖∫ ω, (gam ω : ℂ) * (star (hp ω) ⬝ᵥ Hp ω - star (hm ω) ⬝ᵥ Hm ω -
      (star (gp ω) ⬝ᵥ Gp ω - star (gm ω) ⬝ᵥ Gm ω))‖ ≤ K1 + K2 + K3 + K4 := by
  obtain ⟨j1, k1⟩ := k1
  obtain ⟨j2, k2⟩ := k2
  obtain ⟨j3, k3⟩ := k3
  obtain ⟨j4, k4⟩ := k4
  calc _ ≤ ∫ ω, ‖(gam ω : ℂ) * (star (hp ω) ⬝ᵥ Hp ω - star (hm ω) ⬝ᵥ Hm ω -
        (star (gp ω) ⬝ᵥ Gp ω - star (gm ω) ⬝ᵥ Gm ω))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (vn (d1 ω) * vn (Hp ω) + vn (d2 ω) * vn (d3 ω) + vn (d4 ω) * vn (d5 ω) +
        vn (gm ω) * vn (d6 ω)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
          (((j1.add j2).add j3).add j4) (Filter.Eventually.of_forall fun ω => ?_)
        have := coh_pt_bound (gam ω) (hgam ω) (hp ω) (hm ω) (gp ω) (gm ω)
          (Hp ω) (Hm ω) (Gp ω) (Gm ω)
        rw [e1, e6, e2, e3, e4, e5] at this
        exact this
    _ = (∫ ω, vn (d1 ω) * vn (Hp ω)) + (∫ ω, vn (d2 ω) * vn (d3 ω)) +
        (∫ ω, vn (d4 ω) * vn (d5 ω)) + (∫ ω, vn (gm ω) * vn (d6 ω)) := by
        have j12 : Integrable (fun ω => vn (d1 ω) * vn (Hp ω) + vn (d2 ω) * vn (d3 ω)) :=
          j1.add j2
        have j123 : Integrable (fun ω => vn (d1 ω) * vn (Hp ω) + vn (d2 ω) * vn (d3 ω) +
          vn (d4 ω) * vn (d5 ω)) := j12.add j3
        rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2]
    _ ≤ K1 + K2 + K3 + K4 := by gcongr

lemma sq_shift_le (σ t : ℝ) (hσ : 0 < σ) (ht : 0 ≤ t) (D : ℝ) :
    D ^ 2 * (t ^ 2 + 1 / (4 * σ ^ 2)) ≤ (D * (t + 1 / (2 * σ))) ^ 2 := by
  have : (t + 1 / (2 * σ)) ^ 2 = t ^ 2 + 1 / (4 * σ ^ 2) + t / σ := by field_simp; ring
  have h2 : 0 ≤ t / σ := by positivity
  rw [mul_pow, this]
  nlinarith [sq_nonneg D]

/-- **per-time coherent bound** -/
lemma coh_t_bound (σ β t : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (ht : 0 ≤ t) (dH : EigD H) (dG : EigD G)
    (hH : H.IsHermitian) (hG : G.IsHermitian) (A : Op n q)
    (a b : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖(∫ ω, pInt σ β t dH.U A dH.E a b ω) - (∫ ω, pInt σ β (-t) dH.U A dH.E a b ω) -
      ((∫ ω, pInt σ β t dG.U A dG.E a b ω) - (∫ ω, pInt σ β (-t) dG.U A dG.E a b ω))‖ ≤
      (12 * t + 8 * σ * t ^ 2) * (‖H - G‖ * ‖A‖ ^ 2 * vn a * vn b) := by
  have iH1 := pInt_integrable σ β t hσ hβ dH.U A dH.E a b
  have iH2 := pInt_integrable σ β (-t) hσ hβ dH.U A dH.E a b
  have iG1 := pInt_integrable σ β t hσ hβ dG.U A dG.E a b
  have iG2 := pInt_integrable σ β (-t) hσ hβ dG.U A dG.E a b
  have iHd : Integrable (fun ω => pInt σ β t dH.U A dH.E a b ω -
      pInt σ β (-t) dH.U A dH.E a b ω) := iH1.sub iH2
  have iGd : Integrable (fun ω => pInt σ β t dG.U A dG.E a b ω -
      pInt σ β (-t) dG.U A dG.E a b ω) := iG1.sub iG2
  rw [← integral_sub iH1 iH2, ← integral_sub iG1 iG2, ← integral_sub iHd iGd]
  have hint : ∀ ω, pInt σ β t dH.U A dH.E a b ω - pInt σ β (-t) dH.U A dH.E a b ω -
      (pInt σ β t dG.U A dG.E a b ω - pInt σ β (-t) dG.U A dG.E a b ω) =
      ((gammaM β σ ω : ℝ) : ℂ) *
        (star (Fv σ t (cfam dH.U A a) (lfam dH.E) ω) ⬝ᵥ Fv σ t (cfam dH.U A b) (lfam dH.E) ω -
          star (Fv σ (-t) (cfam dH.U A a) (lfam dH.E) ω) ⬝ᵥ Fv σ (-t) (cfam dH.U A b) (lfam dH.E) ω -
          (star (Fv σ t (cfam dG.U A a) (lfam dG.E) ω) ⬝ᵥ Fv σ t (cfam dG.U A b) (lfam dG.E) ω -
          star (Fv σ (-t) (cfam dG.U A a) (lfam dG.E) ω) ⬝ᵥ
            Fv σ (-t) (cfam dG.U A b) (lfam dG.E) ω)) := by
    intro ω; simp only [pInt]; ring
  simp_rw [hint]
  set Da := ‖H - G‖ * ‖A‖ * vn a with hDa
  set Db := ‖H - G‖ * ‖A‖ * vn b with hDb
  have hAa : 0 ≤ ‖A‖ * vn a := mul_nonneg (norm_nonneg _) (vn_nonneg a)
  have hAb : 0 ≤ ‖A‖ * vn b := mul_nonneg (norm_nonneg _) (vn_nonneg b)
  have hDa0 : 0 ≤ Da := by rw [hDa, mul_assoc]; exact mul_nonneg (norm_nonneg _) hAa
  have hDb0 : 0 ≤ Db := by rw [hDb, mul_assoc]; exact mul_nonneg (norm_nonneg _) hAb
  have hs : 0 ≤ t + 1 / (2 * σ) := by positivity
  obtain ⟨i1x, b1x⟩ := L2d_diff σ t hσ dH dG hH hG A a
  obtain ⟨i1y, b1y⟩ := L2_fam σ t hσ dH hH A b
  obtain ⟨i2x, b2x⟩ := L2d_fam σ t hσ dG hG A a
  obtain ⟨i2y, b2y⟩ := L2_diff σ t hσ dH dG hH hG A b
  obtain ⟨i3x, b3x⟩ := L2_diff σ (-t) hσ dH dG hH hG A a
  obtain ⟨i3y, b3y⟩ := L2d_fam σ t hσ dH hH A b
  obtain ⟨i4x, b4x⟩ := L2_fam σ (-t) hσ dG hG A a
  obtain ⟨i4y, b4y⟩ := L2d_diff σ t hσ dH dG hH hG A b
  have k1 := cs_vn
    (F := fun ω => Fv σ t (cdiff dH dG A a) (ldiff dH dG) ω -
      Fv σ (-t) (cdiff dH dG A a) (ldiff dH dG) ω)
    (F' := Fv σ t (cfam dH.U A b) (lfam dH.E))
    ((Fv_continuous σ t _ _).sub (Fv_continuous σ (-t) _ _)) (Fv_continuous σ t _ _)
    i1x i1y (2 * Da * (2 * t)) (‖A‖ * vn b) (mul_nonneg (mul_nonneg zero_le_two hDa0) (by positivity))
    hAb
    (b1x.trans (by nlinarith [sq_nonneg t])) b1y
  have k2 := cs_vn
    (F := fun ω => Fv σ t (cfam dG.U A a) (lfam dG.E) ω - Fv σ (-t) (cfam dG.U A a) (lfam dG.E) ω)
    (F' := Fv σ t (cdiff dH dG A b) (ldiff dH dG))
    ((Fv_continuous σ t _ _).sub (Fv_continuous σ (-t) _ _)) (Fv_continuous σ t _ _)
    i2x i2y (‖A‖ * vn a * (2 * σ * t)) (2 * Db * (t + 1 / (2 * σ)))
    (mul_nonneg hAa (by positivity)) (mul_nonneg (mul_nonneg zero_le_two hDb0) hs)
    (b2x.trans (le_of_eq (by ring))) (b2y.trans (sq_shift_le σ t hσ ht _))
  have k3 := cs_vn
    (F := Fv σ (-t) (cdiff dH dG A a) (ldiff dH dG))
    (F' := fun ω => Fv σ t (cfam dH.U A b) (lfam dH.E) ω - Fv σ (-t) (cfam dH.U A b) (lfam dH.E) ω)
    (Fv_continuous σ (-t) _ _) ((Fv_continuous σ t _ _).sub (Fv_continuous σ (-t) _ _))
    i3x i3y (2 * Da * (t + 1 / (2 * σ))) (‖A‖ * vn b * (2 * σ * t))
    (mul_nonneg (mul_nonneg zero_le_two hDa0) hs) (mul_nonneg hAb (by positivity))
    (b3x.trans (by rw [neg_sq]; exact sq_shift_le σ t hσ ht _)) (b3y.trans (le_of_eq (by ring)))
  have k4 := cs_vn
    (F := Fv σ (-t) (cfam dG.U A a) (lfam dG.E))
    (F' := fun ω => Fv σ t (cdiff dH dG A b) (ldiff dH dG) ω -
      Fv σ (-t) (cdiff dH dG A b) (ldiff dH dG) ω)
    (Fv_continuous σ (-t) _ _) ((Fv_continuous σ t _ _).sub (Fv_continuous σ (-t) _ _))
    i4x i4y (‖A‖ * vn a) (2 * Db * (2 * t)) hAa
    (mul_nonneg (mul_nonneg zero_le_two hDb0) (by positivity)) b4x
    (b4y.trans (by nlinarith [sq_nonneg t]))
  refine (coh_abstract (gammaM β σ) (fun ω => gammaM_le_one β σ ω hβ) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ω => ?_) (fun ω => rfl) (fun ω => ?_) (fun ω => ?_) (fun ω => rfl) (fun ω => ?_)
    _ _ _ _ k1 k2 k3 k4).trans (le_of_eq ?_)
  · simp only [cdiff, ldiff, Fv_elim]; abel
  · simp only [cdiff, ldiff, Fv_elim]
  · simp only [cdiff, ldiff, Fv_elim]
  · simp only [cdiff, ldiff, Fv_elim]; abel
  · rw [hDa, hDb]; field_simp; ring

end CohBound

section MatElem
open MeasureTheory

variable {H G : Op n q}

lemma entIntOn_conj (S : Set ℝ) (P Q : Op n q) (F : ℝ → Op n q) (hF : EntIntOn S F) :
    EntIntOn S (fun t => P * F t * Q) := by
  intro y z
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ (fun b _ =>
    (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _)

/-- matrix elements commute with entrywise integrals -/
lemma ip_matInt (F : ℝ → Op n q) (hF : EntInt F) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    star φ ⬝ᵥ (matInt F *ᵥ ψ) = ∫ ω, star φ ⬝ᵥ (F ω *ᵥ ψ) := by
  simp only [dotProduct, Matrix.mulVec, matInt, Matrix.of_apply, Pi.star_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [integral_mul_const]
    · intro z _; exact (hF y z).mul_const _
  · intro y _
    exact (integrable_finsetSum _ (fun z _ => (hF y z).mul_const _)).const_mul _

lemma ip_integrable (F : ℝ → Op n q) (hF : EntInt F) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (fun ω => star φ ⬝ᵥ (F ω *ᵥ ψ)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact integrable_finsetSum _ (fun y _ =>
    (integrable_finsetSum _ (fun z _ => (hF y z).mul_const _)).const_mul _)

lemma ip_matIntOn (S : Set ℝ) (F : ℝ → Op n q) (hF : EntIntOn S F)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    star φ ⬝ᵥ (matIntOn S F *ᵥ ψ) = ∫ t in S, star φ ⬝ᵥ (F t *ᵥ ψ) := by
  simp only [dotProduct, Matrix.mulVec, matIntOn, Matrix.of_apply, Pi.star_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [integral_mul_const]
    · intro z _; exact (hF y z).mul_const _
  · intro y _
    exact (integrable_finsetSum _ (fun z _ => (hF y z).mul_const _)).const_mul _

lemma ip_integrableOn (S : Set ℝ) (F : ℝ → Op n q) (hF : EntIntOn S F)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    IntegrableOn (fun t => star φ ⬝ᵥ (F t *ᵥ ψ)) S := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact integrable_finsetSum _ (fun y _ =>
    (integrable_finsetSum _ (fun z _ => (hF y z).mul_const _)).const_mul _)

lemma ip_ct (M : Op n q) (φ v : QAlgorithms.Qubits (n * q) → ℂ) :
    star φ ⬝ᵥ (Mᴴ *ᵥ v) = star (M *ᵥ φ) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma phase_cancel (ω t : ℝ) (F F' : QAlgorithms.Qubits (n * q) → ℂ) :
    star (Complex.exp (Complex.I * ω * t) • F) ⬝ᵥ (Complex.exp (Complex.I * ω * t) • F') =
      star F ⬝ᵥ F' := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  have : star (Complex.exp (Complex.I * ω * t)) * Complex.exp (Complex.I * ω * t) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [show -Complex.I * ω * t + Complex.I * ω * t = 0 by ring, Complex.exp_zero]
  rw [mul_comm, this, mul_one]

lemma entInt_cohQ (dK : EigD H) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) (t : ℝ) :
    EntInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • ((oftT H σ A ω t)ᴴ * oftT H σ A ω t)) := by
  have h := entInt_conj (dK.U * dgp dK.E t) (dgm dK.E t * star dK.U) _
    (entInt_DmDm dK.U A dK.E β σ hβ hσ)
  intro y z
  refine (h y z).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  have e := oftT_sq dK.U dK.hU dK.hU' dK.E A σ hσ ω t
  rw [← dK.hK] at e
  rw [e, smul_conj]

/-- `⟨φ, Q_K(t) ψ⟩ = ∫ γ ⟨F_t φ, F_t ψ⟩` -/
lemma ip_cohQ (dK : EigD H) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) (t : ℝ)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    star φ ⬝ᵥ (cohQ H β σ A t *ᵥ ψ) = ∫ ω, pInt σ β t dK.U A dK.E φ ψ ω := by
  unfold cohQ
  rw [ip_matInt _ (entInt_cohQ dK A β σ hβ hσ t)]
  congr 1
  funext ω
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, ip_ct]
  unfold pInt
  congr 1
  have e1 := oftT_vec dK.U dK.hU dK.hU' dK.E A σ hσ ω t φ
  have e2 := oftT_vec dK.U dK.hU dK.hU' dK.E A σ hσ ω t ψ
  rw [← dK.hK] at e1 e2
  rw [e1, e2, phase_cancel]

end MatElem

section CohDiff
open MeasureTheory

variable {H G : Op n q}

lemma entIntOn_coh (dK : EigD H) (A : Op n q) (β σ : ℝ) (hβ : 0 < β) (hσ : 0 < σ) :
    EntIntOn (Set.Ioi 0) (fun t => ((cKernel β t : ℝ) : ℂ) •
      (cohQ H β σ A t - cohQ H β σ A (-t))) := by
  have hin : EntIntOn (Set.Ioi 0) (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) •
      (dgp dK.E t * Mm dK.U A dK.E β σ * dgm dK.E t -
        dgp dK.E (-t) * Mm dK.U A dK.E β σ * dgm dK.E (-t))) := by
    intro j k
    simp_rw [coh_entry]
    exact (coh_kernel_integral β _ hβ).1.const_mul _
  have h := entIntOn_conj (Set.Ioi 0) dK.U (star dK.U) _ hin
  intro y z
  refine (h y z).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  have e1 := cohQ_eig dK.U dK.hU dK.hU' dK.E A β σ hβ.le hσ t
  have e2 := cohQ_eig dK.U dK.hU dK.hU' dK.E A β σ hβ.le hσ (-t)
  rw [← dK.hK] at e1 e2
  rw [e1, e2, ← smul_conj]
  simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]

/-- `⟨φ, C_K ψ⟩ = ∫_0^∞ c(t) (P_K(t) - P_K(-t)) dt` -/
lemma ip_coherent (dK : EigD H) (A : Op n q) (β σ : ℝ) (hβ : 0 < β) (hσ : 0 < σ)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    IntegrableOn (fun t => ((cKernel β t : ℝ) : ℂ) * ((∫ ω, pInt σ β t dK.U A dK.E φ ψ ω) -
      (∫ ω, pInt σ β (-t) dK.U A dK.E φ ψ ω))) (Set.Ioi 0) ∧
    star φ ⬝ᵥ (coherent H β σ A *ᵥ ψ) = ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
      ((∫ ω, pInt σ β t dK.U A dK.E φ ψ ω) - (∫ ω, pInt σ β (-t) dK.U A dK.E φ ψ ω)) := by
  have hpt : ∀ t, star φ ⬝ᵥ ((((cKernel β t : ℝ) : ℂ) • (cohQ H β σ A t - cohQ H β σ A (-t))) *ᵥ ψ)
      = ((cKernel β t : ℝ) : ℂ) * ((∫ ω, pInt σ β t dK.U A dK.E φ ψ ω) -
        (∫ ω, pInt σ β (-t) dK.U A dK.E φ ψ ω)) := by
    intro t
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      ip_cohQ dK A β σ hβ.le hσ t, ip_cohQ dK A β σ hβ.le hσ (-t)]
  constructor
  · have := ip_integrableOn (Set.Ioi 0) _ (entIntOn_coh dK A β σ hβ hσ) φ ψ
    exact this.congr_fun (fun t _ => hpt t) measurableSet_Ioi
  · unfold coherent
    rw [ip_matIntOn _ _ (entIntOn_coh dK A β σ hβ hσ)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)

lemma cK_le (β t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    cKernel β t ≤ Real.exp (-(Real.pi / β) * t) / (Real.pi * t) := by
  unfold cKernel
  have hpi := Real.pi_pos
  set x := 2 * Real.pi * t / β with hx
  have hx0 : 0 < x := by positivity
  have hsh := sinh_ge x hx0.le
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  have hexp : Real.exp (-(Real.pi / β) * t) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hx]; field_simp
  rw [hexp]
  have hE := Real.exp_pos (x / 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (Real.pi * t) = (Real.exp (x / 2))⁻¹ * (β * (x / 2 * Real.exp (x / 2))) := by
        rw [hx]; field_simp
    _ ≤ (Real.exp (x / 2))⁻¹ * (β * Real.sinh x) := by gcongr

lemma texp_le (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    t * Real.exp (-c * t) ≤ 2 / c * Real.exp (-(c / 2) * t) := by
  have h1 : c / 2 * t ≤ Real.exp (c / 2 * t) := by
    have := Real.add_one_le_exp (c / 2 * t); linarith
  have e : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * (Real.exp (c / 2 * t))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e]
  have hE := Real.exp_pos (c / 2 * t)
  have hE2 := Real.exp_pos (-(c / 2) * t)
  have h2 : t * (Real.exp (c / 2 * t))⁻¹ ≤ 2 / c := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    calc t = 2 / c * (c / 2 * t) := by field_simp
      _ ≤ 2 / c * Real.exp (c / 2 * t) := by gcongr
  calc t * (Real.exp (-(c / 2) * t) * (Real.exp (c / 2 * t))⁻¹)
      = (t * (Real.exp (c / 2 * t))⁻¹) * Real.exp (-(c / 2) * t) := by ring
    _ ≤ 2 / c * Real.exp (-(c / 2) * t) := by gcongr

/-- the time-integrand bound -/
lemma cK_poly_le (β σ t : ℝ) (hβ : 0 < β) (hσ : 0 < σ) (ht : 0 < t) :
    cKernel β t * (12 * t + 8 * σ * t ^ 2) ≤
      (12 / Real.pi + 16 * σ * β / Real.pi ^ 2) * Real.exp (-(Real.pi / (2 * β)) * t) := by
  have hpi := Real.pi_pos
  have h1 := cK_le β t hβ ht
  have hc : 0 < Real.pi / β := by positivity
  have h2 := texp_le (Real.pi / β) t hc ht.le
  have hE1 : Real.exp (-(Real.pi / β) * t) ≤ Real.exp (-(Real.pi / (2 * β)) * t) := by
    apply Real.exp_le_exp.mpr
    have : Real.pi / (2 * β) * t ≤ Real.pi / β * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      rw [div_le_div_iff₀ (by positivity) hβ]; nlinarith
    linarith
  have e2 : Real.pi / β / 2 = Real.pi / (2 * β) := by field_simp
  rw [e2] at h2
  have hpoly : 0 ≤ 12 * t + 8 * σ * t ^ 2 := by positivity
  calc cKernel β t * (12 * t + 8 * σ * t ^ 2)
      ≤ Real.exp (-(Real.pi / β) * t) / (Real.pi * t) * (12 * t + 8 * σ * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hpoly
    _ = 12 / Real.pi * Real.exp (-(Real.pi / β) * t) +
        8 * σ / Real.pi * (t * Real.exp (-(Real.pi / β) * t)) := by
        field_simp
    _ ≤ 12 / Real.pi * Real.exp (-(Real.pi / (2 * β)) * t) +
        8 * σ / Real.pi * (2 / (Real.pi / β) * Real.exp (-(Real.pi / (2 * β)) * t)) := by
        gcongr
    _ = _ := by field_simp; ring

/-- **coherent bound** -/
lemma coh_diff_bound (dH : EigD H) (dG : EigD G) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (A : Op n q) (β σ : ℝ) (hβ : 0 < β) (hσ : 0 < σ) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖star φ ⬝ᵥ (coherent H β σ A *ᵥ ψ) - star φ ⬝ᵥ (coherent G β σ A *ᵥ ψ)‖ ≤
      (24 * β / Real.pi ^ 2 + 32 * σ * β ^ 2 / Real.pi ^ 3) *
        (‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn ψ) := by
  have hpi := Real.pi_pos
  obtain ⟨iH, eH⟩ := ip_coherent dH A β σ hβ hσ φ ψ
  obtain ⟨iG, eG⟩ := ip_coherent dG A β σ hβ hσ φ ψ
  rw [eH, eG, ← integral_sub iH iG]
  set C := ‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn ψ with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (vn_nonneg _)) (vn_nonneg _)
  have hbi : IntegrableOn (fun t : ℝ => (12 / Real.pi + 16 * σ * β / Real.pi ^ 2) *
      Real.exp (-(Real.pi / (2 * β)) * t) * C) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (by
      have : 0 < Real.pi / (2 * β) := by positivity
      linarith) 0).const_mul _).mul_const _
  calc _ ≤ ∫ t in Set.Ioi 0, ‖((cKernel β t : ℝ) : ℂ) * ((∫ ω, pInt σ β t dH.U A dH.E φ ψ ω) -
        (∫ ω, pInt σ β (-t) dH.U A dH.E φ ψ ω)) - ((cKernel β t : ℝ) : ℂ) *
        ((∫ ω, pInt σ β t dG.U A dG.E φ ψ ω) - (∫ ω, pInt σ β (-t) dG.U A dG.E φ ψ ω))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi 0, (12 / Real.pi + 16 * σ * β / Real.pi ^ 2) *
        Real.exp (-(Real.pi / (2 * β)) * t) * C := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _) hbi ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
        have ht' : 0 < t := ht
        have hcK : 0 ≤ cKernel β t := by
          unfold cKernel
          have h0 : 0 < 2 * Real.pi * t / β := by positivity
          have := Real.sinh_pos_iff.mpr h0
          positivity
        dsimp only
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcK]
        have hb := coh_t_bound σ β t hσ hβ.le ht'.le dH dG hH hG A φ ψ
        have hcp := cK_poly_le β σ t hβ hσ ht'
        calc cKernel β t * ‖_‖ ≤ cKernel β t * ((12 * t + 8 * σ * t ^ 2) * C) :=
              mul_le_mul_of_nonneg_left hb hcK
          _ = cKernel β t * (12 * t + 8 * σ * t ^ 2) * C := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcp hC0
    _ = (24 * β / Real.pi ^ 2 + 32 * σ * β ^ 2 / Real.pi ^ 3) * C := by
        rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (by
          have : 0 < Real.pi / (2 * β) := by positivity
          linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp
        ring

end CohDiff

section TraceId
open MeasureTheory

variable {H G : Op n q}

lemma trace_vecMulVec (M : Op n q) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    trace (M * vecMulVec ψ (star φ)) = star φ ⬝ᵥ (M *ᵥ ψ) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring

/-- matrix elements of the trace dual -/
lemma adjointSO_ip (N : Op n q →ₗ[ℂ] Op n q) (O : Op n q) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    star φ ⬝ᵥ (adjointSO N O *ᵥ ψ) = trace (O * N (vecMulVec ψ (star φ))) := by
  have hX : vecMulVec ψ (star φ) = ∑ z, ∑ y, (ψ z * star (φ y)) • single z y (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (vecMulVec ψ (star φ))]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [smul_single, smul_eq_mul, mul_one, vecMulVec_apply, Pi.star_apply]
  rw [hX]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, adjointSO, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma trace_matInt (O : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    trace (O * matInt F) = ∫ ω, trace (O * F ω) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, matInt, Matrix.of_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [integral_const_mul]
    · intro z _; exact (hF z y).const_mul _
  · intro y _; exact integrable_finsetSum _ (fun z _ => (hF z y).const_mul _)

lemma trace_integrable (O : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    Integrable (fun ω => trace (O * F ω)) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply]
  exact integrable_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => (hF z y).const_mul _))

lemma trace_disF (K : Op n q) (β σ : ℝ) (A O : Op n q) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ)
    (ω : ℝ) :
    trace (O * disF K β σ A (vecMulVec ψ (star φ)) ω) =
      ((gammaM β σ ω : ℝ) : ℂ) * (star (oft K σ A ω *ᵥ φ) ⬝ᵥ (O *ᵥ (oft K σ A ω *ᵥ ψ)) -
        (1 / 2 : ℂ) * (star (oft K σ A ω *ᵥ (Oᴴ *ᵥ φ)) ⬝ᵥ (1 *ᵥ (oft K σ A ω *ᵥ ψ)) +
          star (oft K σ A ω *ᵥ φ) ⬝ᵥ (1 *ᵥ (oft K σ A ω *ᵥ (O *ᵥ ψ))))) := by
  unfold disF
  set Â := oft K σ A ω
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_add,
    trace_add]
  simp only [Matrix.one_mulVec]
  have t1 : trace (O * (Â * vecMulVec ψ (star φ) * Âᴴ)) = star (Â *ᵥ φ) ⬝ᵥ (O *ᵥ (Â *ᵥ ψ)) := by
    rw [show O * (Â * vecMulVec ψ (star φ) * Âᴴ) = O * Â * vecMulVec ψ (star φ) * Âᴴ by
      simp only [Matrix.mul_assoc], trace_mul_comm, ← Matrix.mul_assoc, trace_vecMulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ip_ct]
  have t2 : trace (O * (Âᴴ * Â * vecMulVec ψ (star φ))) =
      star (Â *ᵥ (Oᴴ *ᵥ φ)) ⬝ᵥ (Â *ᵥ ψ) := by
    rw [← Matrix.mul_assoc, trace_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show O = (Oᴴ)ᴴ by rw [conjTranspose_conjTranspose], ip_ct, ip_ct,
      conjTranspose_conjTranspose]
  have t3 : trace (O * (vecMulVec ψ (star φ) * (Âᴴ * Â))) =
      star (Â *ᵥ φ) ⬝ᵥ (Â *ᵥ (O *ᵥ ψ)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_vecMulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ip_ct]
  rw [t1, t2, t3]

lemma trace_coh (C O : Op n q) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    trace (O * ((-Complex.I) • (C * vecMulVec ψ (star φ) - vecMulVec ψ (star φ) * C))) =
      (-Complex.I) * (star (Oᴴ *ᵥ φ) ⬝ᵥ (C *ᵥ ψ) - star φ ⬝ᵥ (C *ᵥ (O *ᵥ ψ))) := by
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sub, trace_sub]
  congr 2
  · rw [← Matrix.mul_assoc, trace_vecMulVec, ← Matrix.mulVec_mulVec,
      show O = (Oᴴ)ᴴ by rw [conjTranspose_conjTranspose], ip_ct, conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_vecMulVec,
      ← Matrix.mulVec_mulVec]

end TraceId

section Final1
open MeasureTheory

variable {H G : Op n q}

/-- dissipative bound, as an integrable majorant -/
lemma dis_fn (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (dH : EigD H) (dG : EigD G)
    (hH : H.IsHermitian) (hG : G.IsHermitian) (A P : Op n q)
    (a b : QAlgorithms.Qubits (n * q) → ℂ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ ω, ‖((gammaM β σ ω : ℝ) : ℂ) *
        (star (Fv σ 0 (cfam dH.U A a) (lfam dH.E) ω) ⬝ᵥ (P *ᵥ Fv σ 0 (cfam dH.U A b) (lfam dH.E) ω) -
          star (Fv σ 0 (cfam dG.U A a) (lfam dG.E) ω) ⬝ᵥ
            (P *ᵥ Fv σ 0 (cfam dG.U A b) (lfam dG.E) ω))‖ ≤ g ω) ∧
      ∫ ω, g ω ≤ ‖P‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn a * vn b) / σ) := by
  obtain ⟨iHb, bHb⟩ := L2_fam σ 0 hσ dH hH A b
  obtain ⟨iGa, bGa⟩ := L2_fam σ 0 hσ dG hG A a
  obtain ⟨ida, bda⟩ := L2_diff σ 0 hσ dH dG hH hG A a
  obtain ⟨idb, bdb⟩ := L2_diff σ 0 hσ dH dG hH hG A b
  have hAa : 0 ≤ ‖A‖ * vn a := mul_nonneg (norm_nonneg _) (vn_nonneg a)
  have hAb : 0 ≤ ‖A‖ * vn b := mul_nonneg (norm_nonneg _) (vn_nonneg b)
  have hDa : 0 ≤ ‖H - G‖ * ‖A‖ * vn a := by rw [mul_assoc]; exact mul_nonneg (norm_nonneg _) hAa
  have hDb : 0 ≤ ‖H - G‖ * ‖A‖ * vn b := by rw [mul_assoc]; exact mul_nonneg (norm_nonneg _) hAb
  have e1 : ∀ D : ℝ, (2 * D) ^ 2 * ((0 : ℝ) ^ 2 + 1 / (4 * σ ^ 2)) = (D / σ) ^ 2 := by
    intro D; field_simp; ring
  have k1 := cs_vn (F := Fv σ 0 (cdiff dH dG A a) (ldiff dH dG))
    (F' := Fv σ 0 (cfam dH.U A b) (lfam dH.E)) (Fv_continuous _ _ _ _) (Fv_continuous _ _ _ _)
    ida iHb ((‖H - G‖ * ‖A‖ * vn a) / σ) (‖A‖ * vn b) (div_nonneg hDa hσ.le) hAb
    (by rw [← e1]; exact bda) bHb
  have k2 := cs_vn (F := Fv σ 0 (cfam dG.U A a) (lfam dG.E))
    (F' := Fv σ 0 (cdiff dH dG A b) (ldiff dH dG)) (Fv_continuous _ _ _ _) (Fv_continuous _ _ _ _)
    iGa idb (‖A‖ * vn a) ((‖H - G‖ * ‖A‖ * vn b) / σ) hAa (div_nonneg hDb hσ.le)
    bGa (by rw [← e1]; exact bdb)
  refine ⟨fun ω => ‖P‖ * (vn (Fv σ 0 (cdiff dH dG A a) (ldiff dH dG) ω) *
      vn (Fv σ 0 (cfam dH.U A b) (lfam dH.E) ω) + vn (Fv σ 0 (cfam dG.U A a) (lfam dG.E) ω) *
      vn (Fv σ 0 (cdiff dH dG A b) (ldiff dH dG) ω)), (k1.1.add k2.1).const_mul _, ?_, ?_⟩
  · intro ω
    exact pt_bound _ (gammaM_le_one β σ ω hβ) P _ _ _ _ _ _
      ((Fv_elim σ 0 _ _ _ _ ω).symm) ((Fv_elim σ 0 _ _ _ _ ω).symm)
  · rw [integral_const_mul, integral_add k1.1 k2.1]
    calc ‖P‖ * ((∫ ω, vn (Fv σ 0 (cdiff dH dG A a) (ldiff dH dG) ω) *
          vn (Fv σ 0 (cfam dH.U A b) (lfam dH.E) ω)) + ∫ ω, vn (Fv σ 0 (cfam dG.U A a) (lfam dG.E) ω) *
          vn (Fv σ 0 (cdiff dH dG A b) (ldiff dH dG) ω))
        ≤ ‖P‖ * ((‖H - G‖ * ‖A‖ * vn a) / σ * (‖A‖ * vn b) +
          ‖A‖ * vn a * ((‖H - G‖ * ‖A‖ * vn b) / σ)) := by
          gcongr
          · exact k1.2
          · exact k2.2
      _ = _ := by field_simp; ring

lemma norm_one_le : ‖(1 : Op n q)‖ ≤ 1 := by
  refine opnorm_le_of 1 1 zero_le_one (fun φ ψ => ?_)
  rw [Matrix.one_mulVec, one_mul]
  exact inner_le φ ψ

lemma vn_ct (O : Op n q) (φ : QAlgorithms.Qubits (n * q) → ℂ) : vn (Oᴴ *ᵥ φ) ≤ ‖O‖ * vn φ := by
  have := vn_mulVec Oᴴ φ
  rwa [Matrix.l2_opNorm_conjTranspose] at this

end Final1

section Final2
open MeasureTheory

variable {H G : Op n q}

/-- the dissipative matrix-element integrand -/
noncomputable def Dfun (σ β : ℝ) (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (O : Op n q)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) (ω : ℝ) : ℂ :=
  ((gammaM β σ ω : ℝ) : ℂ) *
    (star (Fv σ 0 (cfam U A φ) (lfam E) ω) ⬝ᵥ (O *ᵥ Fv σ 0 (cfam U A ψ) (lfam E) ω) -
      (1 / 2 : ℂ) * (star (Fv σ 0 (cfam U A (Oᴴ *ᵥ φ)) (lfam E) ω) ⬝ᵥ
          (1 *ᵥ Fv σ 0 (cfam U A ψ) (lfam E) ω) +
        star (Fv σ 0 (cfam U A φ) (lfam E) ω) ⬝ᵥ (1 *ᵥ Fv σ 0 (cfam U A (O *ᵥ ψ)) (lfam E) ω)))

lemma lin_map_exists (dK : EigD H) (A : Op n q) (β : ℝ) (hβ : 0 < β) :
    ∃ N : Op n q →ₗ[ℂ] Op n q, (⇑N : Op n q → Op n q) = lindblad H β A := by
  have hσ : (0 : ℝ) < β⁻¹ := inv_pos.mpr hβ
  have hint : ∀ X, EntInt (disF H β β⁻¹ A X) := fun X => by
    have := entInt_disF dK.U dK.hU dK.hU' dK.E A β β⁻¹ hβ.le hσ X
    rwa [← dK.hK] at this
  exact ⟨{ toFun := lindblad H β A
           map_add' := fun X Y => lindbladSigma_add _ _ _ _ X Y hint
           map_smul' := fun c X => by
             rw [RingHom.id_apply]; exact lindbladSigma_smul _ _ _ _ X c }, rfl⟩

lemma matel_split (dK : EigD H) (A O : Op n q) (β : ℝ) (hβ : 0 < β)
    (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    Integrable (Dfun β⁻¹ β dK.U A dK.E O φ ψ) ∧
    star φ ⬝ᵥ (adjointSO (lindblad H β A) O *ᵥ ψ) =
      (-Complex.I) * (star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent H β β⁻¹ A *ᵥ ψ) -
        star φ ⬝ᵥ (coherent H β β⁻¹ A *ᵥ (O *ᵥ ψ))) + ∫ ω, Dfun β⁻¹ β dK.U A dK.E O φ ψ ω := by
  have hσ : (0 : ℝ) < β⁻¹ := inv_pos.mpr hβ
  have hint : EntInt (disF H β β⁻¹ A (vecMulVec ψ (star φ))) := by
    have := entInt_disF dK.U dK.hU dK.hU' dK.E A β β⁻¹ hβ.le hσ (vecMulVec ψ (star φ))
    rwa [← dK.hK] at this
  have hov : ∀ ω (v : QAlgorithms.Qubits (n * q) → ℂ),
      oft H β⁻¹ A ω *ᵥ v = Fv β⁻¹ 0 (cfam dK.U A v) (lfam dK.E) ω := by
    intro ω v
    have := oft_vec dK.U dK.hU dK.hU' dK.E A β⁻¹ hσ ω v
    rwa [← dK.hK] at this
  have hD : ∀ ω, trace (O * disF H β β⁻¹ A (vecMulVec ψ (star φ)) ω) =
      Dfun β⁻¹ β dK.U A dK.E O φ ψ ω := by
    intro ω
    rw [trace_disF, hov, hov, hov, hov]
    rfl
  have hI := trace_integrable O _ hint
  refine ⟨hI.congr (Filter.Eventually.of_forall hD), ?_⟩
  obtain ⟨N, hN⟩ := lin_map_exists dK A β hβ
  rw [← hN, adjointSO_ip, hN]
  unfold lindblad
  rw [lindbladSigma_eq, Matrix.mul_add, trace_add, trace_coh, trace_matInt O _ hint]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall hD)

end Final2

section Final3
open MeasureTheory

variable {H G : Op n q}

lemma norm_sub_half (T1 T2 T3 : ℂ) :
    ‖T1 - (1 / 2 : ℂ) * (T2 + T3)‖ ≤ ‖T1‖ + 1 / 2 * (‖T2‖ + ‖T3‖) := by
  calc ‖T1 - (1 / 2 : ℂ) * (T2 + T3)‖ ≤ ‖T1‖ + ‖(1 / 2 : ℂ) * (T2 + T3)‖ := norm_sub_le _ _
    _ ≤ ‖T1‖ + 1 / 2 * (‖T2‖ + ‖T3‖) := by
        gcongr
        rw [norm_mul]
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
          rw [norm_div, norm_one, Complex.norm_two]
        rw [this]
        gcongr
        exact norm_add_le _ _

/-- **the Lipschitz bound on matrix elements** -/
lemma lind_matel_bound (dH : EigD H) (dG : EigD G) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (A O : Op n q) (β : ℝ) (hβ : 0 < β) (φ ψ : QAlgorithms.Qubits (n * q) → ℂ) :
    ‖star φ ⬝ᵥ ((adjointSO (lindblad H β A) O - adjointSO (lindblad G β A) O) *ᵥ ψ)‖ ≤
      12 * β * (‖H - G‖ * ‖A‖ ^ 2 * ‖O‖ * vn φ * vn ψ) := by
  have hσ : (0 : ℝ) < β⁻¹ := inv_pos.mpr hβ
  have hpi := Real.pi_gt_three
  obtain ⟨iH, eH⟩ := matel_split dH A O β hβ φ ψ
  obtain ⟨iG, eG⟩ := matel_split dG A O β hβ φ ψ
  rw [Matrix.sub_mulVec, dotProduct_sub, eH, eG]
  set X := ‖H - G‖ * ‖A‖ ^ 2 * ‖O‖ * vn φ * vn ψ with hX
  have hA2 : 0 ≤ ‖A‖ ^ 2 := sq_nonneg _
  have hX0 : 0 ≤ X := by
    rw [hX]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hA2)
      (norm_nonneg _)) (vn_nonneg _)) (vn_nonneg _)
  set Kc := 24 * β / Real.pi ^ 2 + 32 * β⁻¹ * β ^ 2 / Real.pi ^ 3 with hKc
  -- coherent pieces
  have c1 := coh_diff_bound dH dG hH hG A β β⁻¹ hβ hσ (Oᴴ *ᵥ φ) ψ
  have c2 := coh_diff_bound dH dG hH hG A β β⁻¹ hβ hσ φ (O *ᵥ ψ)
  have hc1 : ‖star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent H β β⁻¹ A *ᵥ ψ) -
      star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent G β β⁻¹ A *ᵥ ψ)‖ ≤ Kc * X := by
    refine c1.trans ?_
    have hK0 : 0 ≤ Kc := by rw [hKc]; positivity
    apply mul_le_mul_of_nonneg_left _ hK0
    have := vn_ct O φ
    rw [hX]
    have h1 : 0 ≤ ‖H - G‖ * ‖A‖ ^ 2 := mul_nonneg (norm_nonneg _) hA2
    calc ‖H - G‖ * ‖A‖ ^ 2 * vn (Oᴴ *ᵥ φ) * vn ψ ≤ ‖H - G‖ * ‖A‖ ^ 2 * (‖O‖ * vn φ) * vn ψ := by
          gcongr; exact vn_nonneg _
      _ = _ := by ring
  have hc2 : ‖star φ ⬝ᵥ (coherent H β β⁻¹ A *ᵥ (O *ᵥ ψ)) -
      star φ ⬝ᵥ (coherent G β β⁻¹ A *ᵥ (O *ᵥ ψ))‖ ≤ Kc * X := by
    refine c2.trans ?_
    have hK0 : 0 ≤ Kc := by rw [hKc]; positivity
    apply mul_le_mul_of_nonneg_left _ hK0
    have := vn_mulVec O ψ
    rw [hX]
    have h1 : 0 ≤ ‖H - G‖ * ‖A‖ ^ 2 * vn φ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hA2) (vn_nonneg _)
    calc ‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn (O *ᵥ ψ) ≤ ‖H - G‖ * ‖A‖ ^ 2 * vn φ * (‖O‖ * vn ψ) := by
          gcongr
      _ = _ := by ring
  -- dissipative pieces
  obtain ⟨g1, ig1, pg1, bg1⟩ := dis_fn β⁻¹ β hσ hβ.le dH dG hH hG A O φ ψ
  obtain ⟨g2, ig2, pg2, bg2⟩ := dis_fn β⁻¹ β hσ hβ.le dH dG hH hG A 1 (Oᴴ *ᵥ φ) ψ
  obtain ⟨g3, ig3, pg3, bg3⟩ := dis_fn β⁻¹ β hσ hβ.le dH dG hH hG A 1 φ (O *ᵥ ψ)
  have hdis : ‖(∫ ω, Dfun β⁻¹ β dH.U A dH.E O φ ψ ω) - (∫ ω, Dfun β⁻¹ β dG.U A dG.E O φ ψ ω)‖ ≤
      4 * β * X := by
    rw [← integral_sub iH iG]
    have hig : Integrable (fun ω => g1 ω + 1 / 2 * (g2 ω + g3 ω)) :=
      ig1.add ((ig2.add ig3).const_mul _)
    calc _ ≤ ∫ ω, ‖Dfun β⁻¹ β dH.U A dH.E O φ ψ ω - Dfun β⁻¹ β dG.U A dG.E O φ ψ ω‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (g1 ω + 1 / 2 * (g2 ω + g3 ω)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _) hig
            (Filter.Eventually.of_forall fun ω => ?_)
          have e : Dfun β⁻¹ β dH.U A dH.E O φ ψ ω - Dfun β⁻¹ β dG.U A dG.E O φ ψ ω =
              ((gammaM β β⁻¹ ω : ℝ) : ℂ) *
                (star (Fv β⁻¹ 0 (cfam dH.U A φ) (lfam dH.E) ω) ⬝ᵥ
                    (O *ᵥ Fv β⁻¹ 0 (cfam dH.U A ψ) (lfam dH.E) ω) -
                  star (Fv β⁻¹ 0 (cfam dG.U A φ) (lfam dG.E) ω) ⬝ᵥ
                    (O *ᵥ Fv β⁻¹ 0 (cfam dG.U A ψ) (lfam dG.E) ω)) -
              (1 / 2 : ℂ) * (((gammaM β β⁻¹ ω : ℝ) : ℂ) *
                (star (Fv β⁻¹ 0 (cfam dH.U A (Oᴴ *ᵥ φ)) (lfam dH.E) ω) ⬝ᵥ
                    (1 *ᵥ Fv β⁻¹ 0 (cfam dH.U A ψ) (lfam dH.E) ω) -
                  star (Fv β⁻¹ 0 (cfam dG.U A (Oᴴ *ᵥ φ)) (lfam dG.E) ω) ⬝ᵥ
                    (1 *ᵥ Fv β⁻¹ 0 (cfam dG.U A ψ) (lfam dG.E) ω)) +
                ((gammaM β β⁻¹ ω : ℝ) : ℂ) *
                (star (Fv β⁻¹ 0 (cfam dH.U A φ) (lfam dH.E) ω) ⬝ᵥ
                    (1 *ᵥ Fv β⁻¹ 0 (cfam dH.U A (O *ᵥ ψ)) (lfam dH.E) ω) -
                  star (Fv β⁻¹ 0 (cfam dG.U A φ) (lfam dG.E) ω) ⬝ᵥ
                    (1 *ᵥ Fv β⁻¹ 0 (cfam dG.U A (O *ᵥ ψ)) (lfam dG.E) ω))) := by
            unfold Dfun; ring
          dsimp only
          rw [e]
          refine (norm_sub_half _ _ _).trans ?_
          have := pg1 ω; have := pg2 ω; have := pg3 ω
          linarith
      _ = (∫ ω, g1 ω) + 1 / 2 * ((∫ ω, g2 ω) + (∫ ω, g3 ω)) := by
          have i23 : Integrable (fun ω => g2 ω + g3 ω) := ig2.add ig3
          rw [integral_add ig1 (i23.const_mul _), integral_const_mul, integral_add ig2 ig3]
      _ ≤ ‖O‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn ψ) / β⁻¹) + 1 / 2 *
          (‖(1 : Op n q)‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn (Oᴴ *ᵥ φ) * vn ψ) / β⁻¹) +
           ‖(1 : Op n q)‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn (O *ᵥ ψ)) / β⁻¹)) := by
          gcongr
      _ ≤ ‖O‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn ψ) / β⁻¹) + 1 / 2 *
          (1 * (2 * (‖H - G‖ * ‖A‖ ^ 2 * (‖O‖ * vn φ) * vn ψ) / β⁻¹) +
           1 * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * (‖O‖ * vn ψ)) / β⁻¹)) := by
          have h1 : 0 ≤ ‖H - G‖ * ‖A‖ ^ 2 := mul_nonneg (norm_nonneg _) hA2
          have t2 : ‖(1 : Op n q)‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn (Oᴴ *ᵥ φ) * vn ψ) / β⁻¹) ≤
              1 * (2 * (‖H - G‖ * ‖A‖ ^ 2 * (‖O‖ * vn φ) * vn ψ) / β⁻¹) := by
            apply mul_le_mul norm_one_le _ _ zero_le_one
            · apply div_le_div_of_nonneg_right _ hσ.le
              apply mul_le_mul_of_nonneg_left _ zero_le_two
              apply mul_le_mul_of_nonneg_right _ (vn_nonneg ψ)
              exact mul_le_mul_of_nonneg_left (vn_ct O φ) h1
            · exact div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg h1 (vn_nonneg _))
                (vn_nonneg _))) hσ.le
          have t3 : ‖(1 : Op n q)‖ * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * vn (O *ᵥ ψ)) / β⁻¹) ≤
              1 * (2 * (‖H - G‖ * ‖A‖ ^ 2 * vn φ * (‖O‖ * vn ψ)) / β⁻¹) := by
            apply mul_le_mul norm_one_le _ _ zero_le_one
            · apply div_le_div_of_nonneg_right _ hσ.le
              apply mul_le_mul_of_nonneg_left _ zero_le_two
              exact mul_le_mul_of_nonneg_left (vn_mulVec O ψ)
                (mul_nonneg h1 (vn_nonneg φ))
            · exact div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg h1 (vn_nonneg _))
                (vn_nonneg _))) hσ.le
          linarith
      _ = 4 * β * X := by rw [hX]; field_simp; ring
  -- combine
  have e : (-Complex.I) * (star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent H β β⁻¹ A *ᵥ ψ) -
        star φ ⬝ᵥ (coherent H β β⁻¹ A *ᵥ (O *ᵥ ψ))) + (∫ ω, Dfun β⁻¹ β dH.U A dH.E O φ ψ ω) -
      ((-Complex.I) * (star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent G β β⁻¹ A *ᵥ ψ) -
        star φ ⬝ᵥ (coherent G β β⁻¹ A *ᵥ (O *ᵥ ψ))) + (∫ ω, Dfun β⁻¹ β dG.U A dG.E O φ ψ ω)) =
      (-Complex.I) * ((star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent H β β⁻¹ A *ᵥ ψ) -
          star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent G β β⁻¹ A *ᵥ ψ)) -
        (star φ ⬝ᵥ (coherent H β β⁻¹ A *ᵥ (O *ᵥ ψ)) -
          star φ ⬝ᵥ (coherent G β β⁻¹ A *ᵥ (O *ᵥ ψ)))) +
      ((∫ ω, Dfun β⁻¹ β dH.U A dH.E O φ ψ ω) - (∫ ω, Dfun β⁻¹ β dG.U A dG.E O φ ψ ω)) := by ring
  rw [e]
  have hK : 2 * Kc + 4 * β ≤ 12 * β := by
    rw [hKc]
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    have hpi3 : 27 < Real.pi ^ 3 := by nlinarith
    have e1 : 32 * β⁻¹ * β ^ 2 / Real.pi ^ 3 = 32 * β / Real.pi ^ 3 := by field_simp
    rw [e1]
    have h1 : 24 * β / Real.pi ^ 2 ≤ 24 * β / 9 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    have h2 : 32 * β / Real.pi ^ 3 ≤ 32 * β / 27 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi3.le
    linarith
  calc _ ≤ ‖(-Complex.I) * ((star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent H β β⁻¹ A *ᵥ ψ) -
          star (Oᴴ *ᵥ φ) ⬝ᵥ (coherent G β β⁻¹ A *ᵥ ψ)) -
        (star φ ⬝ᵥ (coherent H β β⁻¹ A *ᵥ (O *ᵥ ψ)) -
          star φ ⬝ᵥ (coherent G β β⁻¹ A *ᵥ (O *ᵥ ψ))))‖ +
        ‖(∫ ω, Dfun β⁻¹ β dH.U A dH.E O φ ψ ω) - (∫ ω, Dfun β⁻¹ β dG.U A dG.E O φ ψ ω)‖ :=
        norm_add_le _ _
    _ ≤ (Kc * X + Kc * X) + 4 * β * X := by
        gcongr
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add hc1 hc2)
    _ = (2 * Kc + 4 * β) * X := by ring
    _ ≤ 12 * β * X := mul_le_mul_of_nonneg_right hK hX0

end Final3

end W54

end LipPart

section CorPart

open Matrix
open scoped Matrix.Norms.L2Operator

namespace W54
open StationarityTest

variable {n q : ℕ}

lemma pauli1_sq (c : Fin 4) (u v : Bool) :
    ∑ b, pauli1 c u b * pauli1 c b v = if u = v then 1 else 0 := by
  fin_cases c <;> cases u <;> cases v <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

/-- the label of a wire -/
def wlab (P : PauliString n q) (w : Fin (n * q)) : Fin 4 :=
  P (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2

lemma pauli_mat_wire (P : PauliString n q) (y z : QAlgorithms.Qubits (n * q)) :
    P.mat y z = ∏ w, pauli1 (wlab P w) (y w) (z w) := by
  unfold PauliString.mat
  rw [Matrix.of_apply, ← Fintype.prod_prod_type']
  rw [← Equiv.prod_comp finProdFinEquiv (fun w => pauli1 (wlab P w) (y w) (z w))]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  simp [wlab]

lemma pauli_mat_sq (P : PauliString n q) : P.mat * P.mat = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp_rw [pauli_mat_wire, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w b => pauli1 (wlab P w) (y w) b * pauli1 (wlab P w) b (z w))]
  simp_rw [pauli1_sq]
  rw [Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    obtain ⟨w, hw⟩ : ∃ w, y w ≠ z w := by
      by_contra hc; push Not at hc; exact hyz (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [if_neg hw])

lemma pauli_norm_le (P : PauliString n q) : ‖P.mat‖ ≤ 1 := by
  have hu : P.mat ∈ unitary (Op n q) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, pauli_mat_herm, pauli_mat_sq]
    exact ⟨rfl, rfl⟩
  exact (CStarRing.norm_of_mem_unitary hu).le

lemma ham_sub_norm {k : ℕ} (Γ : Finset (KLocal n q k)) (h g : KLocal n q k → ℝ) :
    ‖ham Γ h - ham Γ g‖ ≤ ∑ γ ∈ Γ, |h γ - g γ| := by
  unfold ham
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ _ => ?_))
  rw [← sub_smul, norm_smul]
  have : ‖(((h γ : ℝ) : ℂ) - ((g γ : ℝ) : ℂ))‖ = |h γ - g γ| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [this]
  calc |h γ - g γ| * ‖γ.1.mat‖ ≤ |h γ - g γ| * 1 :=
        mul_le_mul_of_nonneg_left (pauli_norm_le _) (abs_nonneg _)
    _ = _ := mul_one _

/-- an eigen-decomposition of a Hermitian operator -/
noncomputable def eigOf (K : Op n q) (hK : K.IsHermitian) : EigD K where
  U := (hK.eigenvectorUnitary : Op n q)
  E := hK.eigenvalues
  hU := Unitary.coe_star_mul_self _
  hU' := Unitary.coe_mul_star_self _
  hK := by
    conv_lhs => rw [hK.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl

/-- the superoperator norm bound -/
lemma superNorm_le_of (N : Op n q → Op n q) (B : ℝ) (_hB : 0 ≤ B)
    (h : ∀ O : Op n q, ‖O‖ ≤ 1 → ‖N O‖ ≤ B) : superNorm N ≤ B := by
  unfold superNorm
  apply csSup_le
  · exact ⟨_, 0, by rw [specNorm_eq, norm_zero]; exact zero_le_one, rfl⟩
  · rintro r ⟨O, hO, rfl⟩
    rw [specNorm_eq] at hO ⊢
    exact h O hO

lemma overlap_self {k : ℕ} (γ : KLocal n q k) : Overlap γ γ := by
  unfold Overlap
  rw [disjoint_self, Finset.bot_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  have h0 : γ.1 ≠ 0 := γ.2.1
  obtain ⟨i, hi⟩ : ∃ i, γ.1 i ≠ 0 := by
    by_contra hc; push Not at hc; exact h0 (funext hc)
  obtain ⟨j, hj⟩ : ∃ j, γ.1 i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hi (funext hc)
  exact ⟨i, by simp [siteSupport]; exact ⟨j, hj⟩⟩

end W54

end CorPart

open StationarityTest
open scoped Matrix.Norms.L2Operator

theorem solution {n q k d : ℕ} (Γ : Finset (KLocal n q k)) (hdeg : DegreeLe Γ d)
    (h g : KLocal n q k → ℝ) (hh : ∀ γ ∈ Γ, |h γ| ≤ 1) (hg : ∀ γ ∈ Γ, |g γ| ≤ 1)
    {β : ℝ} (hβ : 0 < β) (i : Fin n) (a : PauliString n q) (ha : a ∈ singleSite i)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (hclose : ∀ γ ∈ Γ, |h γ - g γ| ≤ η)
    (hout : ∀ γ ∈ Γ, γ ∉ clauseBall Γ (Sum.inl i) ℓ → h γ = g γ) :
    superNorm (fun O => adjointSO (lindblad (ham Γ h) β a.mat) O -
        adjointSO (lindblad (ham Γ g) β a.mat) O) ≤
      32 * β * d * η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by
  have hH := W54.ham_herm Γ h
  have hG := W54.ham_herm Γ g
  set dH := W54.eigOf (ham Γ h) hH
  set dG := W54.eigOf (ham Γ g) hG
  -- the norm of the Hamiltonian difference
  have hdiff : ‖ham Γ h - ham Γ g‖ ≤ η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by
    refine (W54.ham_sub_norm Γ h g).trans ?_
    have hsub : clauseBall Γ (Sum.inl i) ℓ ⊆ Γ := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub (fun γ hγ hn => by rw [hout γ hγ hn, sub_self, abs_zero])]
    calc ∑ γ ∈ clauseBall Γ (Sum.inl i) ℓ, |h γ - g γ|
        ≤ ∑ γ ∈ clauseBall Γ (Sum.inl i) ℓ, η :=
          Finset.sum_le_sum (fun γ hγ => hclose γ (hsub hγ))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA : ‖a.mat‖ ≤ 1 := W54.pauli_norm_le a
  have hB0 : 0 ≤ 12 * β * ‖ham Γ h - ham Γ g‖ := by positivity
  -- the Lipschitz bound
  have key : superNorm (fun O => adjointSO (lindblad (ham Γ h) β a.mat) O -
      adjointSO (lindblad (ham Γ g) β a.mat) O) ≤ 12 * β * ‖ham Γ h - ham Γ g‖ := by
    apply W54.superNorm_le_of _ _ hB0
    intro O hO
    refine W54.opnorm_le_of _ _ hB0 (fun φ ψ => ?_)
    refine (W54.lind_matel_bound dH dG hH hG a.mat O β hβ φ ψ).trans ?_
    have hφ := W54.vn_nonneg φ
    have hψ := W54.vn_nonneg ψ
    have hA2 : ‖a.mat‖ ^ 2 ≤ 1 := by
      have := norm_nonneg a.mat
      nlinarith
    have h1 : ‖ham Γ h - ham Γ g‖ * ‖a.mat‖ ^ 2 * ‖O‖ ≤ ‖ham Γ h - ham Γ g‖ := by
      have h0 := norm_nonneg (ham Γ h - ham Γ g)
      have hO0 := norm_nonneg O
      calc ‖ham Γ h - ham Γ g‖ * ‖a.mat‖ ^ 2 * ‖O‖ ≤ ‖ham Γ h - ham Γ g‖ * 1 * 1 := by
            gcongr
        _ = _ := by ring
    have h2 : 0 ≤ W54.vn φ * W54.vn ψ := mul_nonneg hφ hψ
    calc 12 * β * (‖ham Γ h - ham Γ g‖ * ‖a.mat‖ ^ 2 * ‖O‖ * W54.vn φ * W54.vn ψ)
        = 12 * β * (‖ham Γ h - ham Γ g‖ * ‖a.mat‖ ^ 2 * ‖O‖) * (W54.vn φ * W54.vn ψ) := by ring
      _ ≤ 12 * β * ‖ham Γ h - ham Γ g‖ * (W54.vn φ * W54.vn ψ) := by
          apply mul_le_mul_of_nonneg_right _ h2
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 12 * β * ‖ham Γ h - ham Γ g‖ * W54.vn φ * W54.vn ψ := by ring
  refine key.trans ?_
  -- compare constants
  by_cases hΓ : Γ = ∅
  · subst hΓ
    simp [ham]
    positivity
  · obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ
    have hd : (1 : ℝ) ≤ d := by
      have := hdeg γ hγ
      have h1 : 1 ≤ (Γ.filter fun γ' => Overlap γ γ').card :=
        Finset.card_pos.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, W54.overlap_self γ⟩⟩
      exact_mod_cast h1.trans this
    have hc : 0 ≤ η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by positivity
    calc 12 * β * ‖ham Γ h - ham Γ g‖ ≤ 12 * β * (η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ)) := by
          gcongr
      _ ≤ 32 * β * d * (η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ)) := by
          have : 12 * β ≤ 32 * β * d := by nlinarith
          exact mul_le_mul_of_nonneg_right this hc
      _ = _ := by ring
