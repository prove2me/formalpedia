-- Prove2me | solution 1 for DatkoDelayWave.BoundaryDelay.undelayed_real_part
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:05.792982+00:00
-- url     : https://prove2.me/submissions/29186d82-93ec-4c01-af33-93cd1318e550

import Mathlib
import Definitions.hex_09.hex_61.Def_DatkoDelayWave_BoundaryDelay_DelayedWave

open DatkoDelayWave.BoundaryDelay

private lemma firstOrder {g : ℝ → ℂ} (z : ℂ) (hg : Continuous g)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (z * g t) t)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    g x = Complex.exp (z * x) * g 0 := by
  let F : ℝ → ℂ := fun t => Complex.exp (-(z * t)) * g t
  have hc : Continuous F := by unfold F; fun_prop
  have hF : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F 0 t := by
    intro t ht
    have he : HasDerivAt (fun u : ℝ => Complex.exp (-(z * u)))
        (Complex.exp (-(z * t)) * (-z)) t :=
      (hasDerivAt_const_mul (x := (t : ℂ)) z).neg.cexp.comp_ofReal
    unfold F
    convert! he.fun_mul (hd t ⟨ht.1, ht.2.trans_le hx.2⟩) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℂ)) hx.1 hc.continuousOn hF intervalIntegrable_const
  have heq : Complex.exp (-(z * x)) * g x - g 0 = 0 := by
    simpa [F] using hi.symm
  rw [← sub_eq_zero.mp heq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

theorem solution (k : ℝ) (hk : 0 < k) (hk1 : k ≠ 1) :
    ∀ ω ∈ delaySpectrum 0 k 0,
      ω.re = (1 / 2) * Real.log |(k - 1) / (k + 1)| ∧ ω.re < 0 := by
  rintro ω ⟨φ, hφ, x, hx, hne⟩
  have dφ := hφ.contDiff.differentiable (by norm_num)
  have ddφ := hφ.contDiff.differentiable_deriv_two
  -- Both φ' + ωφ and φ' - ωφ satisfy first-order equations.
  have mode (z : ℂ) (hz : z ^ 2 = ω ^ 2) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      deriv φ t + z * φ t = Complex.exp (z * t) * deriv φ 0 := by
    let g := fun s => deriv φ s + z * φ s
    have hg : Continuous g := ddφ.continuous.add (continuous_const.mul dφ.continuous)
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (z * g s) s := by
      intro s hs
      unfold g
      convert! (ddφ s).hasDerivAt.fun_add ((dφ s).hasDerivAt.const_mul z) using 1
      rw [hφ.ode s hs, Complex.ofReal_zero, zero_add, ← hz]
      ring
    simpa [g, hφ.left] using firstOrder z hg hd t ht
  have hd0 : deriv φ 0 ≠ 0 := by
    intro h0
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (-ω * φ s) s := by
      intro s hs
      have h := mode ω rfl s (Set.Ioo_subset_Icc_self hs)
      rw [h0, mul_zero] at h
      rw [neg_mul, ← eq_neg_of_add_eq_zero_left h]
      exact (dφ s).hasDerivAt
    exact hne (by simpa [hφ.left] using firstOrder (-ω) dφ.continuous hd x hx)
  have hp := mode ω rfl 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hm := mode (-ω) (neg_sq ω) 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_one, mul_one] at hp hm
  have hr : deriv φ 1 + (k : ℂ) * ω * φ 1 = 0 := by simpa using hφ.right
  have hchar : ((k : ℂ) + 1) * Complex.exp ω = ((k : ℂ) - 1) * Complex.exp (-ω) := by
    apply mul_right_cancel₀ hd0
    linear_combination 2 * hr - ((k : ℂ) + 1) * hp + ((k : ℂ) - 1) * hm
  have hkpos : 0 < k + 1 := by linarith
  have hden : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast hkpos.ne'
  have hexp : Complex.exp (ω + ω) = (((k - 1) / (k + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
      eq_div_iff hden, Complex.exp_add]
    calc
      _ = ((k : ℂ) + 1) * Complex.exp ω * Complex.exp ω := by ring
      _ = _ := by rw [hchar, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hexp
  simp only [Complex.norm_exp, Complex.add_re, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have heq : ω.re = (1 / 2) * Real.log |(k - 1) / (k + 1)| := by
    rw [← hnorm, Real.log_exp]
    ring
  refine ⟨heq, ?_⟩
  have hpos := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hk1) hkpos.ne')
  have hlt : |(k - 1) / (k + 1)| < 1 := by
    rw [abs_div, abs_of_pos hkpos, div_lt_one hkpos, abs_lt]
    constructor <;> linarith
  rw [heq]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hpos hlt)
