-- Prove2me | solution 1 for LefebvreVariations.mub_exists_nine
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:31:50.79193+00:00
-- url     : https://prove2.me/submissions/b88a8795-d28e-42dd-b7ef-d919bf410b5b

import Mathlib
import Definitions.hex_a7.hex_2f.Def_DesignTest_IsMUBFamily

/-! A complete set of ten mutually unbiased bases of `ℂ⁹` (Wootters–Fields): the standard basis and,
for each `a ∈ 𝔽₉`, the vectors `x ↦ ω^{Tr(a x² + b x)} / 3`, `ω = e^{2πi/3}`.
Entries are Eisenstein integers `p.1 + p.2 · ω`, stored as `ℤ × ℤ`; the integer identities are
checked by `decide +kernel`. -/

namespace MUBCert9

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_sq : ω ^ 2 = -1 - ω := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

lemma star_ω : star ω = -1 - ω := by
  apply Complex.ext <;> simp [ω]; ring

/-- The complex number `p.1 + p.2 · ω`. -/
noncomputable def toC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * ω

def mulE (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

def conjE (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, -p.2)

def normE (p : ℤ × ℤ) : ℤ := p.1 * p.1 - p.1 * p.2 + p.2 * p.2

lemma toC_mulE (p q : ℤ × ℤ) : toC (mulE p q) = toC p * toC q := by
  simp only [toC, mulE]; push_cast; linear_combination (-(p.2 : ℂ) * q.2) * ω_sq

lemma toC_conjE (p : ℤ × ℤ) : toC (conjE p) = star (toC p) := by
  simp only [toC, conjE, star_add, star_mul', star_ω, Complex.star_def, map_intCast]
  push_cast; ring

lemma normSq_toC (p : ℤ × ℤ) : Complex.normSq (toC p) = (normE p : ℝ) := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [toC, ω, normE, Complex.normSq_apply]
  simp
  nlinarith [h]

/-- Eisenstein Hermitian product `Σ conj(u j) * v j`. -/
def eip {d : ℕ} (u v : Fin d → ℤ × ℤ) : ℤ × ℤ :=
  (∑ j, (mulE (conjE (u j)) (v j)).1, ∑ j, (mulE (conjE (u j)) (v j)).2)

lemma toC_eip {d : ℕ} (u v : Fin d → ℤ × ℤ) :
    toC (eip u v) = ∑ j, star (toC (u j)) * toC (v j) := by
  simp only [← toC_conjE, ← toC_mulE]
  simp only [toC, eip, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

noncomputable def mkVec {d : ℕ} (k : ℕ) (u : Fin d → ℤ × ℤ) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt k)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => toC (u j))

lemma inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → ℤ × ℤ) :
    inner ℂ (mkVec k u) (mkVec k' v) =
      (((Real.sqrt k)⁻¹ * (Real.sqrt k')⁻¹ : ℝ) : ℂ) * toC (eip u v) := by
  rw [mkVec, mkVec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_toLp_toLp, toC_eip]
  simp only [dotProduct, Pi.star_apply, Complex.conj_ofReal, Complex.ofReal_mul, RCLike.star_def]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext j
  ring

lemma toC_nat (k : ℕ) : toC ((k : ℤ), 0) = (k : ℂ) := by simp [toC]

lemma toC_zero : toC (0, 0) = 0 := by simp [toC]

lemma norm_mkVec {d : ℕ} (k : ℕ) (hk : 0 < k) (u : Fin d → ℤ × ℤ) (h : eip u u = ((k : ℤ), 0)) :
    ‖mkVec k u‖ = 1 := by
  have h1 := inner_mkVec k k u u
  rw [h, toC_nat] at h1
  have hs : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ * (k : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀]
    exact_mod_cast hk.ne'
  have h3 : ‖mkVec k u‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h1, ← hs, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h4 := norm_nonneg (mkVec k u)
  nlinarith

lemma normsq_inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → ℤ × ℤ) :
    ‖inner ℂ (mkVec k u) (mkVec k' v)‖ ^ 2 = ((normE (eip u v) : ℤ) : ℝ) / ((k : ℝ) * k') := by
  rw [inner_mkVec, norm_mul, mul_pow, Complex.norm_real, ← Complex.normSq_eq_norm_sq,
    normSq_toC, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- From the integer identities to `IsMUBFamily`. -/
theorem isMUB_of {d n : ℕ} (W : Fin n → Fin d → Fin d → ℤ × ℤ) (k : Fin n → ℕ)
    (hk : ∀ r, 0 < k r)
    (horth : ∀ r i j, eip (W r i) (W r j) = if i = j then ((k r : ℤ), 0) else (0, 0))
    (hunb : ∀ r s, r ≠ s → ∀ i j, normE (eip (W r i) (W s j)) * d = (k r : ℤ) * k s) :
    ∃ B : Fin n → Fin d → DesignTest.PureVec d, DesignTest.IsMUBFamily B := by
  refine ⟨fun r i => ⟨mkVec (k r) (W r i), ?_⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact norm_mkVec _ (hk r) _ (by simpa using horth r i i)
  · intro r
    rw [orthonormal_iff_ite]
    intro i j
    simp only
    rw [inner_mkVec, horth]
    split_ifs with hij
    · have hs : (Real.sqrt (k r))⁻¹ * (Real.sqrt (k r))⁻¹ * (k r : ℝ) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀]
        exact_mod_cast (hk r).ne'
      rw [toC_nat]
      exact_mod_cast hs
    · simp [toC_zero]
  · intro r s hrs i j
    simp only
    rw [normsq_inner_mkVec]
    have h' : ((normE (eip (W r i) (W s j)) : ℤ) : ℝ) * d = (k r : ℝ) * k s := by
      exact_mod_cast hunb r s hrs i j
    have hkr : (k r : ℝ) * k s ≠ 0 := by have := hk r; have := hk s; positivity
    have hd : (d : ℝ) ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at h'
      exact hkr h'.symm
    rw [div_eq_div_iff hkr hd]
    linarith

/-- Entry codes: `0 ↦ 1`, `1 ↦ ω`, `2 ↦ ω² = -1 - ω`, `3 ↦ 0`. -/
def dec (c : ℕ) : ℤ × ℤ := if c = 0 then (1, 0) else if c = 1 then (0, 1) else if c = 2 then (-1, -1) else (0, 0)

def T : Fin 10 → Fin 9 → Fin 9 → ℕ :=
  ![![![0, 3, 3, 3, 3, 3, 3, 3, 3], ![3, 0, 3, 3, 3, 3, 3, 3, 3], ![3, 3, 0, 3, 3, 3, 3, 3, 3], ![3, 3, 3, 0, 3, 3, 3, 3, 3], ![3, 3, 3, 3, 0, 3, 3, 3, 3], ![3, 3, 3, 3, 3, 0, 3, 3, 3], ![3, 3, 3, 3, 3, 3, 0, 3, 3], ![3, 3, 3, 3, 3, 3, 3, 0, 3], ![3, 3, 3, 3, 3, 3, 3, 3, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 1, 2, 0, 1, 2], ![0, 2, 1, 0, 2, 1, 0, 2, 1], ![0, 0, 0, 2, 2, 2, 1, 1, 1], ![0, 1, 2, 2, 0, 1, 1, 2, 0], ![0, 2, 1, 2, 1, 0, 1, 0, 2], ![0, 0, 0, 1, 1, 1, 2, 2, 2], ![0, 1, 2, 1, 2, 0, 2, 0, 1], ![0, 2, 1, 1, 0, 2, 2, 1, 0]],
  ![![0, 0, 0, 0, 2, 1, 0, 1, 2], ![0, 1, 2, 0, 0, 0, 0, 2, 1], ![0, 2, 1, 0, 1, 2, 0, 0, 0], ![0, 0, 0, 2, 1, 0, 1, 2, 0], ![0, 1, 2, 2, 2, 2, 1, 0, 2], ![0, 2, 1, 2, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 0, 2, 2, 0, 1], ![0, 1, 2, 1, 1, 1, 2, 1, 0], ![0, 2, 1, 1, 2, 0, 2, 2, 2]],
  ![![0, 0, 0, 0, 1, 2, 0, 2, 1], ![0, 1, 2, 0, 2, 1, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 1, 2], ![0, 0, 0, 2, 0, 1, 1, 0, 2], ![0, 1, 2, 2, 1, 0, 1, 1, 1], ![0, 2, 1, 2, 2, 2, 1, 2, 0], ![0, 0, 0, 1, 2, 0, 2, 1, 0], ![0, 1, 2, 1, 0, 2, 2, 2, 2], ![0, 2, 1, 1, 1, 1, 2, 0, 1]],
  ![![0, 1, 1, 2, 0, 0, 2, 0, 0], ![0, 2, 0, 2, 1, 2, 2, 1, 2], ![0, 0, 2, 2, 2, 1, 2, 2, 1], ![0, 1, 1, 1, 2, 2, 0, 1, 1], ![0, 2, 0, 1, 0, 1, 0, 2, 0], ![0, 0, 2, 1, 1, 0, 0, 0, 2], ![0, 1, 1, 0, 1, 1, 1, 2, 2], ![0, 2, 0, 0, 2, 0, 1, 0, 1], ![0, 0, 2, 0, 0, 2, 1, 1, 0]],
  ![![0, 1, 1, 2, 2, 1, 2, 1, 2], ![0, 2, 0, 2, 0, 0, 2, 2, 1], ![0, 0, 2, 2, 1, 2, 2, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 2, 0], ![0, 2, 0, 1, 2, 2, 0, 0, 2], ![0, 0, 2, 1, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 2, 1, 0, 1], ![0, 2, 0, 0, 1, 1, 1, 1, 0], ![0, 0, 2, 0, 2, 0, 1, 2, 2]],
  ![![0, 1, 1, 2, 1, 2, 2, 2, 1], ![0, 2, 0, 2, 2, 1, 2, 0, 0], ![0, 0, 2, 2, 0, 0, 2, 1, 2], ![0, 1, 1, 1, 0, 1, 0, 0, 2], ![0, 2, 0, 1, 1, 0, 0, 1, 1], ![0, 0, 2, 1, 2, 2, 0, 2, 0], ![0, 1, 1, 0, 2, 0, 1, 1, 0], ![0, 2, 0, 0, 0, 2, 1, 2, 2], ![0, 0, 2, 0, 1, 1, 1, 0, 1]],
  ![![0, 2, 2, 1, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 1, 2, 1, 1, 2], ![0, 1, 0, 1, 2, 1, 1, 2, 1], ![0, 2, 2, 0, 2, 2, 2, 1, 1], ![0, 0, 1, 0, 0, 1, 2, 2, 0], ![0, 1, 0, 0, 1, 0, 2, 0, 2], ![0, 2, 2, 2, 1, 1, 0, 2, 2], ![0, 0, 1, 2, 2, 0, 0, 0, 1], ![0, 1, 0, 2, 0, 2, 0, 1, 0]],
  ![![0, 2, 2, 1, 2, 1, 1, 1, 2], ![0, 0, 1, 1, 0, 0, 1, 2, 1], ![0, 1, 0, 1, 1, 2, 1, 0, 0], ![0, 2, 2, 0, 1, 0, 2, 2, 0], ![0, 0, 1, 0, 2, 2, 2, 0, 2], ![0, 1, 0, 0, 0, 1, 2, 1, 1], ![0, 2, 2, 2, 0, 2, 0, 0, 1], ![0, 0, 1, 2, 1, 1, 0, 1, 0], ![0, 1, 0, 2, 2, 0, 0, 2, 2]],
  ![![0, 2, 2, 1, 1, 2, 1, 2, 1], ![0, 0, 1, 1, 2, 1, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 1, 1, 2], ![0, 2, 2, 0, 0, 1, 2, 0, 2], ![0, 0, 1, 0, 1, 0, 2, 1, 1], ![0, 1, 0, 0, 2, 2, 2, 2, 0], ![0, 2, 2, 2, 2, 0, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 2, 2], ![0, 1, 0, 2, 1, 1, 0, 0, 1]]]

def W (r : Fin 10) (i j : Fin 9) : ℤ × ℤ := dec (T r i j)

def k (r : Fin 10) : ℕ := if r = 0 then 1 else 9

theorem hk : ∀ r, 0 < k r := by decide

theorem horth : ∀ r i j, eip (W r i) (W r j) = if i = j then ((k r : ℤ), 0) else (0, 0) := by
  decide +kernel

theorem hunb : ∀ r s, r ≠ s → ∀ i j, normE (eip (W r i) (W s j)) * 9 = (k r : ℤ) * k s := by
  decide +kernel

end MUBCert9

theorem solution :
    ∃ B : Fin 10 → Fin 9 → DesignTest.PureVec 9, DesignTest.IsMUBFamily B :=
  MUBCert9.isMUB_of MUBCert9.W MUBCert9.k MUBCert9.hk MUBCert9.horth MUBCert9.hunb
