-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.coneDampedRepresentationClosedHalfPlaneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:41:27.013587+00:00
-- url     : https://prove2.me/submissions/24aee30c-840c-4e8c-a2a8-d73edeb3ce25

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem expNormBound (a c : Complex) (ha : 0 ≤ a.re) (hc : 0 ≤ c.re)
    (z : NNReal × Real) :
    ‖Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact sub_nonpos.mpr (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) z.1.2)
    (mul_nonneg hc (abs_nonneg _)))

private theorem kernelBound (a c : Complex) (ha : 0 ≤ a.re) (hc : 0 ≤ c.re)
    (C : Real) (hC : 1 ≤ C) (hA : ‖a‖ ≤ C) (hB : ‖c‖ ≤ C)
    (z : NNReal × Real) :
    ‖Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1‖ ≤
      (2*C)*min 1 ((z.1 : Real)+|z.2|) := by
  let w := -a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)
  let r := (z.1 : Real)+|z.2|
  have hr : 0 ≤ r := add_nonneg z.1.2 (abs_nonneg _)
  have hw : ‖w‖ ≤ C*r := by
    calc
      _ ≤ ‖-a*(↑(z.1 : Real) : Complex)‖+‖c*(↑(|z.2| : Real) : Complex)‖ := norm_sub_le _ _
      _ = ‖a‖*(z.1 : Real)+‖c‖*|z.2| := by
        simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z.1.2]
      _ ≤ C*(z.1 : Real)+C*|z.2| := add_le_add
        (mul_le_mul_of_nonneg_right hA z.1.2)
        (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
      _ = _ := by dsimp [r]; ring
  have htwo : ‖Complex.exp w-1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp w‖+‖(1:Complex)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        have he := expNormBound a c ha hc z
        change ‖Complex.exp w‖ ≤ 1 at he
        norm_num [norm_one]; linarith
  have hsmall : ‖Complex.exp w-1‖ ≤ 2*(C*r) := by
    by_cases h : ‖w‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_le h).trans (by linarith)
    · have hn : 1 < C*r := lt_of_lt_of_le (lt_of_not_ge h) hw
      linarith
  change ‖Complex.exp w-1‖ ≤ 2*C*min 1 r
  by_cases h : r ≤ 1
  · rw [min_eq_right h]
    linarith
  · rw [min_eq_left (le_of_not_ge h)]
    nlinarith

theorem solution (mu J : Measure (NNReal × Real)) [IsProbabilityMeasure mu]
    (d b : Real) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hi : Integrable (fun z => min 1 ((z.1 : Real)+|z.2|)) J)
    (hrep : ∀ (a c : Complex), 0 < a.re → 0 < c.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) :
    (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
      Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) J ∧
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) ∧
    (∀ s : Real, 0 ≤ s →
      (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
    (∀ s : Real, 0 ≤ s →
      (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) := by
  have hClosed (a c : Complex) (ha : 0 ≤ a.re) (hc : 0 ≤ c.re) :
      Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) J ∧
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J) := by
    let C := 1+‖a‖+‖c‖
    have hC : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg a,norm_nonneg c]
    have hia : ‖a‖ ≤ C := by dsimp [C]; linarith [norm_nonneg c]
    have hic : ‖c‖ ≤ C := by dsimp [C]; linarith [norm_nonneg a]
    let E (a c : Complex) (z : NNReal × Real) :=
      Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))
    have hm (a c : Complex) : Measurable (E a c) := by unfold E; fun_prop
    let g (z : NNReal × Real) := min 1 ((z.1 : Real)+|z.2|)
    have hbound : Integrable (fun z => 2*C*g z) J := hi.const_mul _
    have hj : Integrable (fun z => E a c z-1) J :=
      hbound.mono' ((hm a c).sub measurable_const).aestronglyMeasurable
        (Eventually.of_forall (kernelBound a c ha hc C hC hia hic))
    refine ⟨hj,?_⟩
    let s (n : Nat) : Real := (↑(n+1 : Nat) : Real)⁻¹
    have hs (n : Nat) : 0 < s n := by dsimp [s]; positivity
    have hs1 (n : Nat) : s n ≤ 1 := by
      dsimp [s]
      apply inv_le_one_of_one_le₀
      exact_mod_cast Nat.succ_pos n
    have hslim : Tendsto s atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := Real)).comp (tendsto_add_atTop_nat 1))
    let A (n : Nat) := a+(s n : Complex)
    let B (n : Nat) := c+(s n : Complex)
    have hA (n : Nat) : 0 < (A n).re := by change 0 < a.re + s n; exact add_pos_of_nonneg_of_pos ha (hs n)
    have hB (n : Nat) : 0 < (B n).re := by change 0 < c.re + s n; exact add_pos_of_nonneg_of_pos hc (hs n)
    have hAn (n : Nat) : ‖A n‖ ≤ C := by
      calc
        _ ≤ ‖a‖+‖(s n : Complex)‖ := norm_add_le _ _
        _ ≤ C := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n)]; dsimp [C]; linarith [hs1 n,norm_nonneg c]
    have hBn (n : Nat) : ‖B n‖ ≤ C := by
      calc
        _ ≤ ‖c‖+‖(s n : Complex)‖ := norm_add_le _ _
        _ ≤ C := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n)]; dsimp [C]; linarith [hs1 n,norm_nonneg a]
    have hsc : Tendsto (fun n => (s n : Complex)) atTop (𝓝 0) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hslim
      simpa [Function.comp_def] using hh
    have hAl : Tendsto A atTop (𝓝 a) := by simpa [A] using hsc.const_add a
    have hBl : Tendsto B atTop (𝓝 c) := by simpa [B] using hsc.const_add c
    have hE (z : NNReal × Real) : Tendsto (fun n => E (A n) (B n) z) atTop (𝓝 (E a c z)) := by
      have hh := Complex.continuous_exp.continuousAt.tendsto.comp
        ((hAl.neg.mul_const (↑(z.1 : Real) : Complex)).sub
          (hBl.mul_const (↑(|z.2| : Real) : Complex)))
      exact hh
    have hmL := tendsto_integral_of_dominated_convergence (μ := mu)
      (F := fun n => E (A n) (B n)) (f := E a c) (fun _ => (1:Real))
      (fun n => (hm _ _).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (expNormBound _ _ (hA n).le (hB n).le))
      (Eventually.of_forall hE)
    have hjL := tendsto_integral_of_dominated_convergence (μ := J)
      (F := fun n z => E (A n) (B n) z-1) (f := fun z => E a c z-1)
      (fun z => 2*C*g z) (fun n => ((hm _ _).sub measurable_const).aestronglyMeasurable)
      hbound (fun n => Eventually.of_forall (kernelBound _ _ (hA n).le (hB n).le C hC (hAn n) (hBn n)))
      (Eventually.of_forall fun z => (hE z).sub_const 1)
    have hR := Complex.continuous_exp.continuousAt.tendsto.comp
      (((hAl.neg.mul_const (d : Complex)).sub (hBl.mul_const (b : Complex))).add hjL)
    have hh : Tendsto (fun n => ∫ z, E (A n) (B n) z ∂mu) atTop
        (𝓝 (Complex.exp (-a*(d : Complex)-c*(b : Complex)+∫ z, E a c z-1 ∂J))) := by
      apply hR.congr'
      filter_upwards [] with n
      exact (hrep (A n) (B n) (hA n) (hB n)).symm
    exact tendsto_nhds_unique hmL hh
  refine ⟨hClosed,?_,?_⟩
  · intro s hs
    obtain ⟨hi',h⟩ := hClosed (s : Complex) 0 (by simpa using hs) (by simp)
    have he : (fun z : NNReal × Real => Complex.exp (-(s : Complex)*(↑(z.1 : Real) : Complex)-0*(↑(|z.2| : Real) : Complex))) =
        fun z => (↑(Real.exp (-s*(z.1 : Real))) : Complex) := by
      funext z
      rw [Complex.ofReal_exp]; push_cast; simp
    have hh : (fun z : NNReal × Real => Complex.exp (-(s : Complex)*(↑(z.1 : Real) : Complex)-0*(↑(|z.2| : Real) : Complex))-1) =
        fun z => (↑(Real.exp (-s*(z.1 : Real))-1) : Complex) := by
      funext z
      change _ = _
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact congrArg (fun x : Complex => x-1) (congrFun he z)
    have hnon : (∫ z, Real.exp (-s*(z.1 : Real))-1 ∂J) ≤ 0 := integral_nonpos fun z =>
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) z.1.2))
    rw [he,hh] at h
    have hm := integral_ofReal (𝕜 := Complex) (μ := mu) (f := fun z : NNReal × Real => Real.exp (-s*(z.1 : Real)))
    have hj := integral_ofReal (𝕜 := Complex) (μ := J) (f := fun z : NNReal × Real => Real.exp (-s*(z.1 : Real))-1)
    change (∫ z, (↑(Real.exp (-s*(z.1 : Real))) : Complex) ∂mu) = (↑(∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) : Complex) at hm
    change (∫ z, (↑(Real.exp (-s*(z.1 : Real))-1) : Complex) ∂J) = (↑(∫ z, Real.exp (-s*(z.1 : Real))-1 ∂J) : Complex) at hj
    rw [hm,hj] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re,zero_mul,sub_zero,Complex.exp_re,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,neg_zero,
      mul_zero,zero_mul,sub_zero,add_zero,Real.cos_zero,mul_one] at h'
    rw [h']
    exact Real.exp_le_exp.mpr (by linarith)
  · intro s hs
    obtain ⟨hi',h⟩ := hClosed 0 (s : Complex) (by simp) (by simpa using hs)
    have he : (fun z : NNReal × Real => Complex.exp (-0*(↑(z.1 : Real) : Complex)-(s : Complex)*(↑(|z.2| : Real) : Complex))) =
        fun z => (↑(Real.exp (-s*|z.2|)) : Complex) := by
      funext z
      rw [Complex.ofReal_exp]; push_cast; simp
    have hh : (fun z : NNReal × Real => Complex.exp (-0*(↑(z.1 : Real) : Complex)-(s : Complex)*(↑(|z.2| : Real) : Complex))-1) =
        fun z => (↑(Real.exp (-s*|z.2|)-1) : Complex) := by
      funext z
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact congrArg (fun x : Complex => x-1) (congrFun he z)
    have hnon : (∫ z, Real.exp (-s*|z.2|)-1 ∂J) ≤ 0 := integral_nonpos fun z =>
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (abs_nonneg _)))
    rw [he,hh] at h
    have hm := integral_ofReal (𝕜 := Complex) (μ := mu) (f := fun z : NNReal × Real => Real.exp (-s*|z.2|))
    have hj := integral_ofReal (𝕜 := Complex) (μ := J) (f := fun z : NNReal × Real => Real.exp (-s*|z.2|)-1)
    change (∫ z, (↑(Real.exp (-s*|z.2|)) : Complex) ∂mu) = (↑(∫ z, Real.exp (-s*|z.2|) ∂mu) : Complex) at hm
    change (∫ z, (↑(Real.exp (-s*|z.2|)-1) : Complex) ∂J) = (↑(∫ z, Real.exp (-s*|z.2|)-1 ∂J) : Complex) at hj
    rw [hm,hj] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re,neg_zero,zero_mul,zero_sub,Complex.exp_re,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,neg_zero,
      mul_zero,zero_mul,sub_zero,add_zero,Real.cos_zero,mul_one] at h'
    rw [h']
    exact Real.exp_le_exp.mpr (by linarith)
