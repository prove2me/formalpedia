-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_10_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T02:14:52.446436+00:00
-- url     : https://prove2.me/submissions/6c198d8c-3913-45b2-aea0-778353f212af

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

section Entry1031aHelpers

/-! ### Step 1: Uniform decay `jacobiTheta₂ (u : ℂ) τ → 1` as `τ.im → +∞` for real `u` -/

private lemma norm_jacobiTheta₂_ofReal_sub_one_le (u : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖jacobiTheta₂ (u : ℂ) τ - 1‖ ≤
      2 * Real.exp (-Real.pi * τ.im) / (1 - Real.exp (-Real.pi * τ.im)) := by
  let r : ℝ := Real.exp (-Real.pi * τ.im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hterm_norm : ∀ k : ℕ,
      ‖jacobiTheta₂_term ((k + 1 : ℕ) : ℤ) (u : ℂ) τ +
        jacobiTheta₂_term (-((k + 1 : ℕ) : ℤ)) (u : ℂ) τ‖ ≤ 2 * r ^ (k + 1) := by
    intro k
    have hsq_ge : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hexp_le : Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * τ.im) ≤ r ^ (k + 1) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      have hπτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
      nlinarith
    have h1 : ‖jacobiTheta₂_term ((k + 1 : ℕ) : ℤ) (u : ℂ) τ‖ ≤ r ^ (k + 1) := by
      rw [norm_jacobiTheta₂_term, Complex.ofReal_im, mul_zero, sub_zero]
      push_cast
      exact hexp_le
    have h2 : ‖jacobiTheta₂_term (-((k + 1 : ℕ) : ℤ)) (u : ℂ) τ‖ ≤ r ^ (k + 1) := by
      rw [norm_jacobiTheta₂_term, Complex.ofReal_im, mul_zero, sub_zero]
      push_cast
      rw [neg_sq]
      exact hexp_le
    have htri := norm_add_le
      (jacobiTheta₂_term ((k + 1 : ℕ) : ℤ) (u : ℂ) τ)
      (jacobiTheta₂_term (-((k + 1 : ℕ) : ℤ)) (u : ℂ) τ)
    linarith
  have hs : HasSum (fun n : ℤ => jacobiTheta₂_term n (u : ℂ) τ) (jacobiTheta₂ (u : ℂ) τ) :=
    hasSum_jacobiTheta₂_term (u : ℂ) hτ
  have hs_nat := hs.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hs_nat
  have hsum_val : jacobiTheta₂ (u : ℂ) τ + jacobiTheta₂_term 0 (u : ℂ) τ -
      (∑ i ∈ Finset.range 1,
        (jacobiTheta₂_term (i : ℤ) (u : ℂ) τ + jacobiTheta₂_term (-(i : ℤ)) (u : ℂ) τ)) =
      jacobiTheta₂ (u : ℂ) τ - 1 := by
    rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, neg_zero, jacobiTheta₂_term, Int.cast_zero, mul_zero, zero_mul,
      zero_pow two_ne_zero, add_zero, Complex.exp_zero]
    ring
  rw [hsum_val] at hs_nat
  have hgeom : HasSum (fun k : ℕ => 2 * r ^ (k + 1)) (2 * r / (1 - r)) := by
    have hg : HasSum (fun k : ℕ => r ^ k) ((1 - r)⁻¹) :=
      hasSum_geometric_of_lt_one hr_pos.le hr_lt1
    have hg1 := hg.mul_left (2 * r)
    have hfun : (fun k : ℕ => 2 * r * r ^ k) = (fun k : ℕ => 2 * r ^ (k + 1)) := by
      ext k; rw [pow_succ]; ring
    have hval2 : 2 * r * (1 - r)⁻¹ = 2 * r / (1 - r) := by ring
    rwa [hfun, hval2] at hg1
  have hnorm_sum : Summable (fun k : ℕ =>
      ‖jacobiTheta₂_term ((k + 1 : ℕ) : ℤ) (u : ℂ) τ +
        jacobiTheta₂_term (-((k + 1 : ℕ) : ℤ)) (u : ℂ) τ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hgeom.summable
  rw [← hs_nat.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((Summable.tsum_le_tsum hterm_norm hnorm_sum hgeom.summable).trans_eq hgeom.tsum_eq)

private lemma tendsto_jacobiTheta₂_ofReal_one (u : ℝ) {τseq : ℕ → ℂ}
    (h_im : Filter.Tendsto (fun N : ℕ => (τseq N).im) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N : ℕ => jacobiTheta₂ (u : ℂ) (τseq N)) Filter.atTop (nhds 1) := by
  suffices h0 : Filter.Tendsto (fun N : ℕ => jacobiTheta₂ (u : ℂ) (τseq N) - 1)
      Filter.atTop (nhds 0) by
    have h1 := h0.add (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using h1
  have hexp0 : Filter.Tendsto (fun N : ℕ => Real.exp (-Real.pi * (τseq N).im))
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun N : ℕ => -Real.pi * (τseq N).im)
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) h_im
    exact Real.tendsto_exp_atBot.comp hbot
  have hub_lim : Filter.Tendsto
      (fun N : ℕ => 2 * Real.exp (-Real.pi * (τseq N).im) /
        (1 - Real.exp (-Real.pi * (τseq N).im)))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun N : ℕ => 2 * Real.exp (-Real.pi * (τseq N).im))
        Filter.atTop (nhds (2 * 0)) := hexp0.const_mul 2
    have hden : Filter.Tendsto (fun N : ℕ => 1 - Real.exp (-Real.pi * (τseq N).im))
        Filter.atTop (nhds (1 - 0)) := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    have hdiv := Filter.Tendsto.div hnum hden (by norm_num)
    have h0 : 2 * (0 : ℝ) / (1 - 0) = 0 := by norm_num
    rwa [h0] at hdiv
  refine squeeze_zero_norm' ?_ hub_lim
  filter_upwards [h_im.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with N hN
  exact norm_jacobiTheta₂_ofReal_sub_one_le u hN

/-! ### Step 2: Euclidean division bijection `Fin a × ℤ ≃ ℤ` and modulo-`a` splitting of `jacobiTheta` -/

private def modEquivInt (a : ℕ) (ha : 0 < a) : Fin a × ℤ ≃ ℤ where
  toFun p := (a : ℤ) * p.2 + (p.1.1 : ℤ)
  invFun n :=
    (⟨(n % (a : ℤ)).toNat, by
        have ha_int : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
        have hlt : n % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos n ha_int
        have hnn : 0 ≤ n % (a : ℤ) := Int.emod_nonneg n ha_int.ne'
        omega⟩,
      n / (a : ℤ))
  left_inv := by
    rintro ⟨⟨j, hj⟩, q⟩
    have ha_int : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    have hj_lt : (j : ℤ) < (a : ℤ) := by exact_mod_cast hj
    have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
    have hmod : ((a : ℤ) * q + (j : ℤ)) % (a : ℤ) = (j : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj_nn hj_lt]
    have hdiv : ((a : ℤ) * q + (j : ℤ)) / (a : ℤ) = q := by
      have hed := Int.mul_ediv_add_emod ((a : ℤ) * q + (j : ℤ)) (a : ℤ)
      rw [hmod] at hed
      have hmul : (a : ℤ) * (((a : ℤ) * q + (j : ℤ)) / (a : ℤ)) = (a : ℤ) * q := by linarith
      exact mul_left_cancel₀ ha_int.ne' hmul
    ext
    · dsimp
      rw [hmod]
      exact Int.toNat_natCast j
    · dsimp
      exact hdiv
  right_inv := by
    intro n
    dsimp
    have ha_int : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    have hnn : 0 ≤ n % (a : ℤ) := Int.emod_nonneg n ha_int.ne'
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mul_ediv_add_emod n (a : ℤ)

private lemma jacobiTheta_split_mod_even {a : ℕ} (ha : 0 < a) (heven : Even a)
    {ε : ℝ} (hε : 0 < ε) :
    ((Real.sqrt ε : ℝ) : ℂ) * jacobiTheta (1 / (a : ℂ) + Complex.I * (ε : ℂ)) =
      (1 / (a : ℂ)) *
        ∑ j ∈ Finset.range a,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
            jacobiTheta₂ ((j : ℂ) / (a : ℂ))
              (Complex.I / ((a : ℂ) ^ 2 * (ε : ℂ))) := by
  obtain ⟨k, hk⟩ := heven
  have ha2k : a = 2 * k := by omega
  set τ : ℂ := 1 / (a : ℂ) + Complex.I * (ε : ℂ)
  have hτ_im : 0 < τ.im := by
    dsimp [τ]
    have ha_real : (1 / (a : ℂ)).im = 0 := by
      have : (1 / (a : ℂ)) = ((1 / (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [hε]
  let F : ℤ → ℂ := fun n => Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ)
  have hF_sum : Summable F := by
    have hs := (hasSum_jacobiTheta₂_term 0 hτ_im).summable
    refine hs.congr (fun n => ?_)
    simp [F, jacobiTheta₂_term]
  let e := modEquivInt a ha
  have h_reind : jacobiTheta τ =
      ∑ j ∈ Finset.range a, ∑' q : ℤ, F ((a : ℤ) * q + (j : ℤ)) := by
    change (∑' n : ℤ, F n) = _
    rw [← e.tsum_eq]
    have hcomp_sum : Summable (F ∘ e) := e.summable_iff.mpr hF_sum
    have hprod := hcomp_sum.tsum_prod' (fun j =>
      hcomp_sum.comp_injective (fun q1 q2 h => by simpa using congrArg Prod.snd h))
    change (∑' p : Fin a × ℤ, (F ∘ e) p) = _
    rw [hprod, tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑' q : ℤ, F ((a : ℤ) * q + (j : ℤ))) a
  rw [h_reind, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have ha_ne_R : (a : ℝ) ≠ 0 := by positivity
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne_R
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  -- Rewrite inner q-series in terms of jacobiTheta₂
  set zj : ℂ := Complex.I * (ε : ℂ) * (a : ℂ) * (j : ℂ)
  set τa : ℂ := Complex.I * (ε : ℂ) * (a : ℂ) ^ 2
  have hinner_eq : (∑' q : ℤ, F ((a : ℤ) * q + (j : ℤ))) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2)) *
        jacobiTheta₂ zj τa := by
    have hterm_q : ∀ q : ℤ,
        F ((a : ℤ) * q + (j : ℤ)) =
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
            Complex.exp (-((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2))) *
          jacobiTheta₂_term q zj τa := by
      intro q
      dsimp [F, τ, zj, τa, jacobiTheta₂_term]
      have h_int_exp : Complex.exp (((k : ℤ) * q ^ 2 + q * (j : ℤ) : ℤ) *
          (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) * q ^ 2 + q * (j : ℤ))
      have hexp_split :
          (Real.pi : ℂ) * Complex.I * (((a : ℤ) * q + (j : ℤ) : ℤ) : ℂ) ^ 2 *
            (1 / (a : ℂ) + Complex.I * (ε : ℂ)) =
          ((Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ) +
              -((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2)) +
            (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) * (Complex.I * (ε : ℂ) * (a : ℂ) * (j : ℂ)) +
              (Real.pi : ℂ) * Complex.I * (q : ℂ) ^ 2 * (Complex.I * (ε : ℂ) * (a : ℂ) ^ 2))) +
          (((k : ℤ) * q ^ 2 + q * (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have ha_2k_C : (a : ℂ) = 2 * (k : ℂ) := by exact_mod_cast ha2k
        push_cast
        field_simp [ha_ne]
        rw [ha_2k_C]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hexp_split, Complex.exp_add, h_int_exp, mul_one, Complex.exp_add, Complex.exp_add]
    simp_rw [hterm_q, tsum_mul_left]
    rfl
  rw [hinner_eq, jacobiTheta₂_functional_equation zj τa]
  -- Simplify (-I * τa) ^ (1 / 2) = √ε * a
  have h_negI_τa : -Complex.I * τa = ((ε * (a : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp [τa]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h_cpow_τa : (-Complex.I * τa) ^ (1 / 2 : ℂ) =
      ((Real.sqrt ε : ℝ) : ℂ) * (a : ℂ) := by
    rw [h_negI_τa]
    have hc := (Complex.ofReal_cpow (by positivity : 0 ≤ ε * (a : ℝ) ^ 2) (1 / 2 : ℝ)).symm
    push_cast at hc ⊢
    rw [hc, ← Real.sqrt_eq_rpow, Real.sqrt_mul hε.le, Real.sqrt_sq (Nat.cast_nonneg a)]
    push_cast
    rfl
  -- Simplify exp (-π * I * zj ^ 2 / τa) = exp (π * ε * j ^ 2)
  have h_exp_cancel : Complex.exp (-((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * zj ^ 2 / τa) = 1 := by
    rw [← Complex.exp_add]
    suffices h0 : -((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2) +
        -(Real.pi : ℂ) * Complex.I * zj ^ 2 / τa = 0 by
      rw [h0, Complex.exp_zero]
    dsimp [zj, τa]
    field_simp [hI_ne, hε_ne, ha_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  -- Simplify zj / τa and -1 / τa
  have h_arg1 : zj / τa = (j : ℂ) / (a : ℂ) := by
    dsimp [zj, τa]
    field_simp [hI_ne, hε_ne, ha_ne]
  have h_arg2 : -1 / τa = Complex.I / ((a : ℂ) ^ 2 * (ε : ℂ)) := by
    dsimp [τa]
    field_simp [hI_ne, hε_ne, ha_ne]
    rw [Complex.I_sq]
  rw [h_cpow_τa, h_arg1, h_arg2]
  have hsqrt_ne : ((Real.sqrt ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  calc ((Real.sqrt ε : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
          Complex.exp (-((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2)) *
          (1 / (((Real.sqrt ε : ℝ) : ℂ) * (a : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * zj ^ 2 / τa) *
            jacobiTheta₂ ((j : ℂ) / (a : ℂ)) (Complex.I / ((a : ℂ) ^ 2 * (ε : ℂ)))))
      = (1 / (a : ℂ)) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
          (Complex.exp (-((Real.pi : ℂ) * (ε : ℂ) * (j : ℂ) ^ 2)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * zj ^ 2 / τa)) *
          jacobiTheta₂ ((j : ℂ) / (a : ℂ)) (Complex.I / ((a : ℂ) ^ 2 * (ε : ℂ))) *
          (((Real.sqrt ε : ℝ) : ℂ) / ((Real.sqrt ε : ℝ) : ℂ)) := by ring
    _ = 1 / (a : ℂ) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
            jacobiTheta₂ ((j : ℂ) / (a : ℂ)) (Complex.I / ((a : ℂ) ^ 2 * (ε : ℂ)))) := by
        rw [h_exp_cancel, div_self hsqrt_ne]
        ring

/-! ### Step 3: Modular double-`S` evaluation of `jacobiTheta` and the quadratic Gauss sum -/

private lemma jacobiTheta_even_nat_add {a : ℕ} (heven : Even a) (z : ℂ) :
    jacobiTheta ((a : ℂ) + z) = jacobiTheta z := by
  obtain ⟨k, hk⟩ := heven
  have ha : a = 2 * k := by omega
  subst ha
  clear hk
  induction k with
  | zero => simp
  | succ m ihm =>
    have hcast : ((2 * (m + 1) : ℕ) : ℂ) + z = (2 : ℂ) + (((2 * m : ℕ) : ℂ) + z) := by
      push_cast; ring
    rw [hcast, jacobiTheta_two_add, ihm]

private lemma jacobiTheta_S_inv {w : ℂ} (hw : 0 < w.im) :
    jacobiTheta (-1 / w) = (-Complex.I * w) ^ (1 / 2 : ℂ) * jacobiTheta w := by
  let wH : UpperHalfPlane := ⟨w, hw⟩
  have hS := jacobiTheta_S_smul wH
  rw [UpperHalfPlane.modular_S_smul] at hS
  change jacobiTheta ((-w)⁻¹) = (-Complex.I * w) ^ (1 / 2 : ℂ) * jacobiTheta w at hS
  rwa [show (-w)⁻¹ = -1 / w by ring] at hS

private lemma cpow_ofReal_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hz),
    Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hr_ne, ← Complex.cpow_def_of_ne_zero hz]

private lemma cpow_nat_mul_I_half {a : ℕ} (ha : 0 < a) :
    ((a : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by
  have ha_real : 0 < (a : ℝ) := by exact_mod_cast ha
  have h1 := cpow_ofReal_pos_mul ha_real Complex.I_ne_zero (1 / 2 : ℂ)
  have ha_cast : (((a : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I := by push_cast; rfl
  rw [ha_cast] at h1
  rw [h1]
  have ha_cpow : (((a : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) := by
    have hc := (Complex.ofReal_cpow ha_real.le (1 / 2 : ℝ)).symm
    push_cast at hc ⊢
    rw [hc, ← Real.sqrt_eq_rpow]
  have hI_cpow : (Complex.I ^ (1 / 2 : ℂ)) = Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
    congr 1
    ring
  rw [ha_cpow, hI_cpow]

private lemma quadratic_gauss_sum_even {a : ℕ} (ha : 0 < a) (heven : Even a) :
    (∑ j ∈ Finset.range a,
      Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ))) =
      ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by
  have ha_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha_C_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_R.ne'
  let ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hε_pos : ∀ N : ℕ, 0 < ε N := fun N => by dsimp [ε]; positivity
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    exact ht.inv_tendsto_atTop.congr (fun _ => inv_eq_one_div _)
  -- Sequence S(N) := √(ε N) * jacobiTheta (1 / a + I * ε N)
  let S : ℕ → ℂ := fun N =>
    ((Real.sqrt (ε N) : ℝ) : ℂ) * jacobiTheta (1 / (a : ℂ) + Complex.I * (ε N : ℂ))
  -- Limit 1 (from modulo-a splitting): S N → (1 / a) * ∑_{j=0}^{a-1} exp(I π j^2 / a)
  let τdual : ℕ → ℂ := fun N => Complex.I / ((a : ℂ) ^ 2 * (ε N : ℂ))
  have hτdual_im : Filter.Tendsto (fun N : ℕ => (τdual N).im) Filter.atTop Filter.atTop := by
    have him_eq : ∀ N : ℕ, (τdual N).im = ((N : ℝ) + 1) / (a : ℝ) ^ 2 := by
      intro N
      dsimp [τdual, ε]
      have hrew : Complex.I / ((a : ℂ) ^ 2 * ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)) =
          ((((N : ℝ) + 1) / (a : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        have hN1_ne : (N : ℂ) + 1 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
        field_simp [ha_C_ne, hN1_ne]
      rw [hrew, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have ht : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (a : ℝ) ^ 2)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      simpa [div_eq_inv_mul] using
        Filter.Tendsto.const_mul_atTop (by positivity : 0 < ((a : ℝ) ^ 2)⁻¹) h1
    exact ht.congr (fun N => (him_eq N).symm)
  have hLim1 : Filter.Tendsto S Filter.atTop
      (nhds ((1 / (a : ℂ)) * ∑ j ∈ Finset.range a,
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)))) := by
    have hsum_t : Filter.Tendsto
        (fun N : ℕ => ∑ j ∈ Finset.range a,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) *
            jacobiTheta₂ ((j : ℂ) / (a : ℂ)) (τdual N))
        Filter.atTop
        (nhds (∑ j ∈ Finset.range a,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ)) * 1)) :=
      tendsto_finsetSum (Finset.range a) (fun j _ => by
        have hj_real : ((j : ℂ) / (a : ℂ)) = (((j : ℝ) / (a : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hj_real]
        exact (tendsto_jacobiTheta₂_ofReal_one ((j : ℝ) / (a : ℝ)) hτdual_im).const_mul _)
    simp only [mul_one] at hsum_t
    have hmul := hsum_t.const_mul (1 / (a : ℂ))
    refine hmul.congr (fun N => ?_)
    exact (jacobiTheta_split_mod_even ha heven (hε_pos N)).symm
  -- Limit 2 (from double S-transformation): S N → (1 / a) * (√a * exp(I π / 4))
  let τhat : ℕ → ℂ := fun N => -(1 / (a : ℂ)) + Complex.I / ((a : ℂ) ^ 2 * (ε N : ℂ))
  have hτhat_im : ∀ N : ℕ, (τhat N).im = (τdual N).im := by
    intro N
    dsimp [τhat, τdual]
    have hre : (1 / (a : ℂ)).im = 0 := by
      have : (1 / (a : ℂ)) = ((1 / (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hre, neg_zero, zero_add]
  have hS_double : ∀ N : ℕ,
      S N = ((Complex.I / (1 / (a : ℂ) + Complex.I * (ε N : ℂ))) ^ (1 / 2 : ℂ)) *
        ((1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ)) *
        jacobiTheta (τhat N) := by
    intro N
    have hεN_pos := hε_pos N
    have hεN_ne : (ε N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεN_pos.ne'
    set τN : ℂ := 1 / (a : ℂ) + Complex.I * (ε N : ℂ)
    have hτN_im : 0 < τN.im := by
      dsimp [τN]
      have : (1 / (a : ℂ)).im = 0 := by
        have h : (1 / (a : ℂ)) = ((1 / (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h, Complex.ofReal_im]
      simp [hεN_pos]
    have hτN_ne : τN ≠ 0 := by
      intro h0; rw [h0, Complex.zero_im] at hτN_im; exact lt_irrefl 0 hτN_im
    set w1 : ℂ := -1 / τN
    have hw1_im : 0 < w1.im := by
      dsimp [w1]
      rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hτN_im (Complex.normSq_pos.mpr hτN_ne)
    have h_inv_w1 : -1 / w1 = τN := by
      dsimp [w1]; field_simp [hτN_ne]
    -- First S-transformation: jacobiTheta τN = (-I * w1)^(1/2) * jacobiTheta w1
    have hS1 := jacobiTheta_S_inv hw1_im
    rw [h_inv_w1] at hS1
    have h_negI_w1 : -Complex.I * w1 = Complex.I / τN := by
      dsimp [w1]; ring
    rw [h_negI_w1] at hS1
    -- Shift w1 by even integer a: jacobiTheta w1 = jacobiTheta ((a : ℂ) + w1)
    rw [← jacobiTheta_even_nat_add heven w1] at hS1
    -- Check that (a : ℂ) + w1 = -1 / τhat N
    have hτhat_im_pos : 0 < (τhat N).im := by
      rw [hτhat_im N]
      have him_val : (τdual N).im = ((N : ℝ) + 1) / (a : ℝ) ^ 2 := by
        dsimp [τdual, ε]
        have hrew : Complex.I / ((a : ℂ) ^ 2 * ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)) =
            ((((N : ℝ) + 1) / (a : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I := by
          push_cast
          have hN1_ne : (N : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
          field_simp [ha_C_ne, hN1_ne]
        rw [hrew, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [him_val]
      positivity
    have hτhat_ne : τhat N ≠ 0 := by
      intro h0; rw [h0, Complex.zero_im] at hτhat_im_pos; exact lt_irrefl 0 hτhat_im_pos
    have hw1_shift : (a : ℂ) + w1 = -1 / τhat N := by
      dsimp [w1]
      rw [eq_div_iff hτhat_ne]
      have hmul_τN : ((a : ℂ) + -1 / τN) * τN = (a : ℂ) * τN - 1 := by
        field_simp [hτN_ne]; ring
      apply mul_right_cancel₀ hτN_ne
      calc ((a : ℂ) + -1 / τN) * τhat N * τN
          = (((a : ℂ) + -1 / τN) * τN) * τhat N := by ring
        _ = ((a : ℂ) * τN - 1) * τhat N := by rw [hmul_τN]
        _ = -1 * τN := by
            dsimp [τN, τhat]
            field_simp [ha_C_ne, hεN_ne]
            ring_nf
            simp only [Complex.I_sq]
            ring
    -- Second S-transformation: jacobiTheta (-1 / τhat N) = (-I * τhat N)^(1/2) * jacobiTheta (τhat N)
    have hS2 := jacobiTheta_S_inv hτhat_im_pos
    rw [hw1_shift, hS2] at hS1
    -- Combine √(ε N) * (-I * τhat N)^(1/2) = (ε N * (-I * τhat N))^(1/2)
    have hsqrt_cpow : ((Real.sqrt (ε N) : ℝ) : ℂ) = ((ε N : ℂ) ^ (1 / 2 : ℂ)) := by
      have hc := Complex.ofReal_cpow hεN_pos.le (1 / 2 : ℝ)
      push_cast at hc ⊢
      rw [← Real.sqrt_eq_rpow] at hc
      exact hc
    have h_negI_τhat_ne : -Complex.I * τhat N ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτhat_ne
    have h_mul_ε : (ε N : ℂ) * (-Complex.I * τhat N) =
        1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ) := by
      dsimp [τhat]
      field_simp [ha_C_ne, hεN_ne]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have h_cpow_comb : ((Real.sqrt (ε N) : ℝ) : ℂ) * ((-Complex.I * τhat N) ^ (1 / 2 : ℂ)) =
        (1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [hsqrt_cpow, ← cpow_ofReal_pos_mul hεN_pos h_negI_τhat_ne (1 / 2 : ℂ), h_mul_ε]
    dsimp [S]
    rw [hS1]
    calc ((Real.sqrt (ε N) : ℝ) : ℂ) *
          ((Complex.I / τN) ^ (1 / 2 : ℂ) *
            ((-Complex.I * τhat N) ^ (1 / 2 : ℂ) * jacobiTheta (τhat N)))
        = (Complex.I / τN) ^ (1 / 2 : ℂ) *
            (((Real.sqrt (ε N) : ℝ) : ℂ) * ((-Complex.I * τhat N) ^ (1 / 2 : ℂ))) *
            jacobiTheta (τhat N) := by ring
      _ = (Complex.I / τN) ^ (1 / 2 : ℂ) *
            (1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
            jacobiTheta (τhat N) := by rw [h_cpow_comb]
  -- Evaluate limits of the 3 factors in hS_double
  have hε_C_lim : Filter.Tendsto (fun N : ℕ => (ε N : ℂ)) Filter.atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hε_lim
    rwa [Complex.ofReal_zero] at h
  have h_fac1 : Filter.Tendsto
      (fun N : ℕ => (Complex.I / (1 / (a : ℂ) + Complex.I * (ε N : ℂ))) ^ (1 / 2 : ℂ))
      Filter.atTop
      (nhds (((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))) := by
    have hbase : Filter.Tendsto
        (fun N : ℕ => Complex.I / (1 / (a : ℂ) + Complex.I * (ε N : ℂ)))
        Filter.atTop (nhds ((a : ℂ) * Complex.I)) := by
      have hden : Filter.Tendsto (fun N : ℕ => 1 / (a : ℂ) + Complex.I * (ε N : ℂ))
          Filter.atTop (nhds (1 / (a : ℂ) + Complex.I * 0)) :=
        tendsto_const_nhds.add (hε_C_lim.const_mul Complex.I)
      rw [mul_zero, add_zero] at hden
      have hdiv := (tendsto_const_nhds (x := Complex.I)).div hden (one_div_ne_zero ha_C_ne)
      have htarget : Complex.I / (1 / (a : ℂ)) = (a : ℂ) * Complex.I := by
        field_simp [ha_C_ne]
      rwa [htarget] at hdiv
    have hslit : (a : ℂ) * Complex.I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      refine Or.inr ?_
      have : ((a : ℂ) * Complex.I).im = (a : ℝ) := by
        have hc : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [this]
      exact ha_R.ne'
    have hcpow := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hbase
    rwa [cpow_nat_mul_I_half ha] at hcpow
  have h_fac2 : Filter.Tendsto
      (fun N : ℕ => (1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ))
      Filter.atTop (nhds (1 / (a : ℂ))) := by
    have hbase : Filter.Tendsto
        (fun N : ℕ => 1 / (a : ℂ) ^ 2 + Complex.I * (ε N : ℂ) / (a : ℂ))
        Filter.atTop (nhds (1 / (a : ℂ) ^ 2)) := by
      have h2 : Filter.Tendsto (fun N : ℕ => Complex.I * (ε N : ℂ) / (a : ℂ))
          Filter.atTop (nhds (Complex.I * 0 / (a : ℂ))) :=
        (hε_C_lim.const_mul Complex.I).div_const (a : ℂ)
      rw [mul_zero, zero_div] at h2
      have h := (tendsto_const_nhds (x := 1 / (a : ℂ) ^ 2)).add h2
      rwa [add_zero] at h
    have hslit : (1 / (a : ℂ) ^ 2) ∈ Complex.slitPlane := by
      have hc : (1 / (a : ℂ) ^ 2) = ((1 / (a : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_mem_slitPlane]
      positivity
    have hcpow := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hbase
    have hval : (1 / (a : ℂ) ^ 2) ^ (1 / 2 : ℂ) = 1 / (a : ℂ) := by
      have hc : (1 / (a : ℂ) ^ 2) = (((((a : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) := by push_cast; ring
      rw [hc]
      have hp := (Complex.ofReal_cpow (by positivity : 0 ≤ ((a : ℝ) ^ 2)⁻¹) (1 / 2 : ℝ)).symm
      push_cast at hp ⊢
      rw [hp, ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq ha_R.le]
      push_cast
      ring
    rwa [hval] at hcpow
  have h_fac3 : Filter.Tendsto (fun N : ℕ => jacobiTheta (τhat N))
      Filter.atTop (nhds 1) := by
    have him : Filter.Tendsto (fun N : ℕ => (τhat N).im) Filter.atTop Filter.atTop :=
      hτdual_im.congr (fun N => (hτhat_im N).symm)
    have h2 := tendsto_jacobiTheta₂_ofReal_one 0 him
    refine h2.congr (fun N => ?_)
    rw [Complex.ofReal_zero, ← jacobiTheta_eq_jacobiTheta₂]
  have hLim2 : Filter.Tendsto S Filter.atTop
      (nhds ((1 / (a : ℂ)) *
        (((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))))) := by
    have hprod := (h_fac1.mul h_fac2).mul h_fac3
    have htarget : (((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) * (1 / (a : ℂ)) * 1 =
      (1 / (a : ℂ)) * (((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) := by ring
    rw [htarget] at hprod
    exact hprod.congr (fun N => (hS_double N).symm)
  have heq := tendsto_nhds_unique hLim1 hLim2
  have h1a_ne : (1 / (a : ℂ)) ≠ 0 := one_div_ne_zero ha_C_ne
  exact mul_left_cancel₀ h1a_ne heq

/-! ### Step 4: Finite DFT of `m ↦ cos(π m² / a)` for even `a > 0` -/

private lemma sum_range_periodic_shift {a : ℕ} {f : ℤ → ℂ}
    (hper : ∀ n : ℤ, f (n + (a : ℤ)) = f n) (s : ℤ) :
    (∑ j ∈ Finset.range a, f ((j : ℤ) + s)) = ∑ j ∈ Finset.range a, f (j : ℤ) := by
  have hstep : ∀ t : ℤ,
      (∑ j ∈ Finset.range a, f ((j : ℤ) + (t + 1))) =
        ∑ j ∈ Finset.range a, f ((j : ℤ) + t) := by
    intro t
    have h1 := Finset.sum_range_succ (fun j : ℕ => f ((j : ℤ) + t)) a
    have h2 := Finset.sum_range_succ' (fun j : ℕ => f ((j : ℤ) + t)) a
    have h2' : (∑ k ∈ Finset.range a, f (((k + 1 : ℕ) : ℤ) + t)) + f (0 + t) =
        ∑ j ∈ Finset.range (a + 1), f ((j : ℤ) + t) := by
      simpa using h2.symm
    have hper_t : f ((a : ℤ) + t) = f (0 + t) := by
      rw [zero_add, add_comm, hper t]
    have hfun : (∑ k ∈ Finset.range a, f (((k + 1 : ℕ) : ℤ) + t)) =
        ∑ j ∈ Finset.range a, f ((j : ℤ) + (t + 1)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      push_cast
      ring_nf
    rw [Nat.cast_zero] at h2
    linear_combination h1 - h2 + hper_t - hfun
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have h := hstep (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at h
    rw [← h, ih]

private lemma ortho_roots_mod_a {a : ℕ} (ha : 0 < a) (d : ℤ) :
    (∑ r ∈ Finset.Icc 1 a,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (r : ℂ) / (a : ℂ))) =
      if (a : ℤ) ∣ d then (a : ℂ) else 0 := by
  have ha_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha_C_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_R.ne'
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (a : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (r : ℂ) / (a : ℂ)) = ζ ^ r := by
    intro r
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hIcc_eq : (∑ r ∈ Finset.Icc 1 a,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (r : ℂ) / (a : ℂ))) =
      ∑ k ∈ Finset.range a, ζ ^ (k + 1) := by
    have h1 : (∑ r ∈ Finset.Icc 1 a,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (r : ℂ) / (a : ℂ))) =
        ∑ r ∈ Finset.Icc 1 a, ζ ^ r :=
      Finset.sum_congr rfl (fun r _ => hpow r)
    have h2 : ∀ n : ℕ, (∑ r ∈ Finset.Icc 1 n, ζ ^ r) = ∑ k ∈ Finset.range n, ζ ^ (k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm, Finset.sum_range_succ]
    rw [h1, h2 a]
  rw [hIcc_eq]
  by_cases hdvd : (a : ℤ) ∣ d
  · rw [if_pos hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [hq]
      push_cast
      have hq_exp : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (q : ℂ)) / (a : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [ha_C_ne]
      rw [hq_exp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · rw [if_neg hdvd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
      have hd_eq_C : (d : ℂ) = (a : ℂ) * (q : ℂ) := by
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ) * (q : ℂ)) := by
          have hq' : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
              (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) :=
            (div_eq_iff ha_C_ne).mp hq
          linear_combination hq'
        exact mul_left_cancel₀ h2piI_ne hmul
      have hd_eq_Z : d = (a : ℤ) * q := by exact_mod_cast hd_eq_C
      exact hdvd ⟨q, hd_eq_Z⟩
    have hζa : ζ ^ a = 1 := by
      rw [← hpow a]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (a : ℂ) / (a : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [ha_C_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hgeom_gen : ∀ (z : ℂ) (n : ℕ),
        (1 - z) * (∑ k ∈ Finset.range n, z ^ (k + 1)) = z * (1 - z ^ n) := by
      intro z n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]
        ring
    have hgeom := hgeom_gen ζ a
    rw [hζa, sub_self, mul_zero] at hgeom
    have h1_sub_ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne1.symm
    exact (mul_eq_zero.mp hgeom).resolve_left h1_sub_ne

private lemma cos_quad_dft_even {a : ℕ} (ha : 0 < a) (heven : Even a) (m : ℤ) :
    Real.cos (Real.pi * (m : ℝ) ^ 2 / (a : ℝ)) =
      (1 / Real.sqrt (a : ℝ)) *
        ∑ r ∈ Finset.Icc 1 a,
          Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
            Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (a : ℝ)) := by
  have ⟨k, hk⟩ := heven
  have ha2k : a = 2 * k := by omega
  have ha_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha_C_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_R.ne'
  have ha_Z : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  let ψ : ℤ → ℂ := fun n => Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) ^ 2 / (a : ℂ))
  have hψ_per : ∀ (n q : ℤ), ψ (n + (a : ℤ) * q) = ψ n := by
    intro n q
    dsimp [ψ]
    have h1 : Complex.exp (((n * q + (k : ℤ) * q ^ 2 : ℤ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I (n * q + (k : ℤ) * q ^ 2)
    rw [← mul_one (Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) ^ 2 / (a : ℂ))),
      ← h1, ← Complex.exp_add]
    congr 1
    have ha_2k_C : (a : ℂ) = 2 * (k : ℂ) := by exact_mod_cast ha2k
    push_cast
    field_simp [ha_C_ne]
    rw [ha_2k_C]
    ring
  have hψ_per1 : ∀ n : ℤ, ψ (n + (a : ℤ)) = ψ n := by
    intro n; simpa using hψ_per n 1
  -- Shifted Gauss sum for every r : ℕ
  have hG_shift : ∀ r : ℕ,
      (∑ j ∈ Finset.range a,
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (a : ℂ))) =
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) := by
    intro r
    have hcomp_sq : ∀ j : ℕ,
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) ^ 2 / (a : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (a : ℂ)) =
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
          ψ ((j : ℤ) + -(r : ℤ)) := by
      intro j
      dsimp [ψ]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ha_C_ne]
      ring
    simp_rw [hcomp_sq, ← Finset.mul_sum, sum_range_periodic_shift hψ_per1 (-(r : ℤ))]
    have hG0 : (∑ j ∈ Finset.range a, ψ (j : ℤ)) =
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by
      simpa [ψ] using quadratic_gauss_sum_even ha heven
    rw [hG0]
    calc Complex.exp (-(Complex.I * (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
          (((Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))
        = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) := by ring
      _ = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  -- Complex DFT inversion for ANY s : ℤ
  have hDFT : ∀ s : ℤ,
      (a : ℂ) * ψ s =
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 a,
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (r : ℂ) / (a : ℂ)) := by
    intro s
    rw [Finset.mul_sum]
    have hrew_r : ∀ r : ℕ,
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (r : ℂ) / (a : ℂ))) =
        ∑ j ∈ Finset.range a,
          ψ (j : ℤ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s - (j : ℤ) : ℤ) : ℂ) * (r : ℂ) / (a : ℂ)) := by
      intro r
      rw [← mul_assoc, ← hG_shift r, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp [ψ]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ha_C_ne]
      ring
    simp_rw [hrew_r]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ortho_roots_mod_a ha]
    -- Unique j0 ∈ range a with (a : ℤ) ∣ (s - j0)
    let j0 : ℕ := (s % (a : ℤ)).toNat
    have hj0_nn : 0 ≤ s % (a : ℤ) := Int.emod_nonneg s ha_Z.ne'
    have hj0_lt_Z : s % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos s ha_Z
    have hj0_cast : (j0 : ℤ) = s % (a : ℤ) := Int.toNat_of_nonneg hj0_nn
    have hj0_mem : j0 ∈ Finset.range a := by
      rw [Finset.mem_range]
      omega
    have hj0_dvd : (a : ℤ) ∣ (s - (j0 : ℤ)) := by
      refine ⟨s / (a : ℤ), ?_⟩
      have hed := Int.mul_ediv_add_emod s (a : ℤ)
      rw [hj0_cast]
      linarith
    rw [Finset.sum_eq_single j0]
    · rw [if_pos hj0_dvd]
      have hs_eq : s = (j0 : ℤ) + (a : ℤ) * (s / (a : ℤ)) := by
        have hed := Int.mul_ediv_add_emod s (a : ℤ)
        rw [hj0_cast]
        linarith
      conv_lhs => rw [hs_eq, hψ_per (j0 : ℤ) (s / (a : ℤ))]
      ring
    · intro j hj hne
      have hndvd : ¬ ((a : ℤ) ∣ (s - (j : ℤ))) := by
        rintro ⟨q, hq⟩
        rw [Finset.mem_range] at hj
        have hj_lt : (j : ℤ) < (a : ℤ) := by exact_mod_cast hj
        have hs_j : s = (j : ℤ) + (a : ℤ) * q := by linarith
        have hmod : s % (a : ℤ) = (j : ℤ) := by
          rw [hs_j, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg j) hj_lt]
        have heq_Z : (j : ℤ) = (j0 : ℤ) := by rw [hj0_cast, hmod]
        exact hne (Nat.cast_injective heq_Z)
      rw [if_neg hndvd, mul_zero]
    · intro hnot
      exact absurd hj0_mem hnot
  -- Average s = m and s = -m, divide by a, and take real parts
  have h_pos := hDFT m
  have h_neg := hDFT (-m)
  have hψ_neg : ψ (-m) = ψ m := by
    dsimp [ψ]; push_cast; rw [neg_sq]
  rw [hψ_neg] at h_neg
  have h_avg : (a : ℂ) * ψ m =
      ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
        ∑ r ∈ Finset.Icc 1 a,
          Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
            ((Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (a : ℝ)) : ℝ) : ℂ) := by
    have hcos_r : ∀ r : ℕ,
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r : ℂ) / (a : ℂ)) +
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (r : ℂ) / (a : ℂ))) / 2 =
        ((Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (a : ℝ)) : ℝ) : ℂ) := by
      intro r
      rw [Complex.ofReal_cos]
      push_cast
      rw [Complex.cos]
      congr 1
      have he1 : 2 * (Real.pi : ℂ) * (r : ℂ) * (m : ℂ) / (a : ℂ) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r : ℂ) / (a : ℂ) := by ring
      have he2 : -(2 * (Real.pi : ℂ) * (r : ℂ) * (m : ℂ) / (a : ℂ)) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) * (r : ℂ) / (a : ℂ) := by ring
      rw [he1, he2]
    -- Use a clean linear combination of h_pos and h_neg
    have hlin : (a : ℂ) * ψ m =
        (((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 a,
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r : ℂ) / (a : ℂ)) +
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 a,
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (r : ℂ) / (a : ℂ))) / 2 := by
      rw [← h_pos, ← h_neg]; ring
    rw [hlin]
    have hmerge : ((((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 a,
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r : ℂ) / (a : ℂ)) +
        ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 a,
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (r : ℂ) / (a : ℂ))) / 2) =
      ((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
        ∑ r ∈ Finset.Icc 1 a,
          Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
            ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r : ℂ) / (a : ℂ)) +
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (r : ℂ) / (a : ℂ))) / 2) := by
      rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hmerge]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => by rw [hcos_r r])
  -- Take real part of h_avg and divide by (a : ℝ)
  have hre_eq := congrArg Complex.re h_avg
  have hre_lhs : ((a : ℂ) * ψ m).re = (a : ℝ) * Real.cos (Real.pi * (m : ℝ) ^ 2 / (a : ℝ)) := by
    have ha_ofr : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    rw [ha_ofr, Complex.re_ofReal_mul]
    congr 1
    dsimp [ψ]
    have hexp_i : Complex.I * (Real.pi : ℂ) * (m : ℂ) ^ 2 / (a : ℂ) =
        ((Real.pi * (m : ℝ) ^ 2 / (a : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_i, Complex.exp_ofReal_mul_I_re]
  have hre_rhs : (((Real.sqrt (a : ℝ) : ℝ) : ℂ) *
      ∑ r ∈ Finset.Icc 1 a,
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ))) *
          ((Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (a : ℝ)) : ℝ) : ℂ)).re =
      Real.sqrt (a : ℝ) *
        ∑ r ∈ Finset.Icc 1 a,
          Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
            Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (a : ℝ)) := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [mul_comm (Complex.exp _), Complex.re_ofReal_mul]
    have hexp_r : Complex.I * ((Real.pi : ℂ) / 4 - (Real.pi : ℂ) * (r : ℂ) ^ 2 / (a : ℂ)) =
        ((Real.pi / 4 - Real.pi * (r : ℝ) ^ 2 / (a : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_r, Complex.exp_ofReal_mul_I_re]
    have htrig : Real.cos (Real.pi / 4 - Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) =
        Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) := by
      have harg : Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ) =
          Real.pi / 2 - (Real.pi / 4 - Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) := by ring
      rw [harg, Real.sin_pi_div_two_sub]
    rw [htrig, mul_comm]
  rw [hre_lhs, hre_rhs] at hre_eq
  have hsqrt_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_R
  have hsq_a : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_R.le
  apply mul_left_cancel₀ ha_R.ne'
  rw [hre_eq]
  have hscale : ∀ X : ℝ,
      Real.sqrt (a : ℝ) * X = (a : ℝ) * ((1 / Real.sqrt (a : ℝ)) * X) := by
    intro X
    calc Real.sqrt (a : ℝ) * X
        = (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) * ((1 / Real.sqrt (a : ℝ)) * X) := by
            field_simp [hsqrt_pos.ne']
      _ = (a : ℝ) * ((1 / Real.sqrt (a : ℝ)) * X) := by rw [hsq_a]
  exact hscale _

/-! ### Step 5: Bernoulli cosine series on `[0, 1]` -/

private lemma hasSum_cos_div_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6 - Real.pi ^ 2 * x * (1 - x)) := by
  have hraw := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  rw [← hasSum_nat_add_iff' 1] at hraw
  rw [Finset.sum_range_one] at hraw
  have h0 : 1 / ((0 : ℕ) : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) * x) = 0 := by
    simp
  have hval : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x - 0 =
      Real.pi ^ 2 / 6 - Real.pi ^ 2 * x * (1 - x) := by
    have hb2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
        x ^ 2 - x + 6⁻¹ := by
      simpa [bernoulliFun] using bernoulliFun_two x
    rw [hb2]
    norm_num [Nat.factorial]
    ring
  rw [h0, hval] at hraw
  have hfun : (fun n : ℕ =>
      1 / ((n + 1 : ℕ) : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) =
      (fun n : ℕ => Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2) := by
    ext n; push_cast; ring
  rwa [hfun] at hraw

end Entry1031aHelpers

theorem solution (a : ℕ) (ha : 0 < a) (heven : Even a) :
    HasSum (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / (a : ℝ)) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt (a : ℝ)
          * ∑ r ∈ Finset.Icc 1 a,
              (r : ℝ) / (a : ℝ) * (1 - (r : ℝ) / (a : ℝ))
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ))) := by
  have ha_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h_each_r : ∀ r ∈ Finset.Icc 1 a,
      HasSum (fun n : ℕ =>
        (1 / Real.sqrt (a : ℝ)) *
          Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
          (Real.cos (2 * Real.pi * ((n : ℝ) + 1) * ((r : ℝ) / (a : ℝ))) / ((n : ℝ) + 1) ^ 2))
        ((1 / Real.sqrt (a : ℝ)) *
          Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
          (Real.pi ^ 2 / 6 - Real.pi ^ 2 * ((r : ℝ) / (a : ℝ)) * (1 - (r : ℝ) / (a : ℝ)))) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hxr : (r : ℝ) / (a : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one ha_R]
      exact_mod_cast hr.2
    exact (hasSum_cos_div_sq hxr).mul_left _
  have h_sum := hasSum_sum h_each_r
  -- Identify the summand via cos_quad_dft_even at m = (n + 1 : ℤ)
  have h_summand : (fun n : ℕ => ∑ r ∈ Finset.Icc 1 a,
      (1 / Real.sqrt (a : ℝ)) *
        Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
        (Real.cos (2 * Real.pi * ((n : ℝ) + 1) * ((r : ℝ) / (a : ℝ))) / ((n : ℝ) + 1) ^ 2)) =
    (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / (a : ℝ)) / ((n : ℝ) + 1) ^ 2) := by
    ext n
    have hdft := cos_quad_dft_even ha heven ((n : ℤ) + 1)
    push_cast at hdft
    rw [hdft]
    rw [div_eq_mul_inv (1 / Real.sqrt (a : ℝ) * _), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have harg : 2 * Real.pi * ((n : ℝ) + 1) * ((r : ℝ) / (a : ℝ)) =
        2 * Real.pi * (r : ℝ) * ((n : ℝ) + 1) / (a : ℝ) := by ring
    rw [harg]
    ring
  -- Identify the value via cos_quad_dft_even at m = 0 (which gives 1 = (1/√a) ∑ sin(...))
  have hm0 := cos_quad_dft_even ha heven 0
  simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, Real.cos_zero,
    mul_one] at hm0
  have h_val : (∑ r ∈ Finset.Icc 1 a,
      (1 / Real.sqrt (a : ℝ)) *
        Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
        (Real.pi ^ 2 / 6 - Real.pi ^ 2 * ((r : ℝ) / (a : ℝ)) * (1 - (r : ℝ) / (a : ℝ)))) =
      Real.pi ^ 2 / 6 -
        Real.pi ^ 2 / Real.sqrt (a : ℝ) *
          ∑ r ∈ Finset.Icc 1 a,
            (r : ℝ) / (a : ℝ) * (1 - (r : ℝ) / (a : ℝ)) *
              Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) := by
    have hsplit : (∑ r ∈ Finset.Icc 1 a,
        (1 / Real.sqrt (a : ℝ)) *
          Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) *
          (Real.pi ^ 2 / 6 - Real.pi ^ 2 * ((r : ℝ) / (a : ℝ)) * (1 - (r : ℝ) / (a : ℝ)))) =
      (Real.pi ^ 2 / 6) *
        ((1 / Real.sqrt (a : ℝ)) *
          ∑ r ∈ Finset.Icc 1 a, Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ))) -
      (Real.pi ^ 2 / Real.sqrt (a : ℝ)) *
        ∑ r ∈ Finset.Icc 1 a,
          (r : ℝ) / (a : ℝ) * (1 - (r : ℝ) / (a : ℝ)) *
            Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / (a : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hsplit, ← hm0, mul_one]
  rwa [h_summand, h_val] at h_sum
