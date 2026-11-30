-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:40:59.660237+00:00
-- url     : https://prove2.me/submissions/440d343d-5035-4d26-86a0-027e490cc1b7

import Theorems.hex_b9.hex_6e.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_ne_zero
import Theorems.hex_1a.hex_74.Thm_CKKSPrecision_FourierUnits_Aux_ell_eq
import Theorems.hex_9a.hex_99.Thm_CKKSPrecision_FourierUnits_Aux_slots_tau_zpow
import Theorems.hex_32.hex_ed.Thm_CKKSPrecision_FourierUnits_Aux_circulant_solve

set_option autoImplicit false

noncomputable section

namespace CKKSL41

open Complex CKKSPrecision.FourierUnits.Spectral

lemma five_pow_two_pow (q : ℕ) : ∃ c : ℕ, 5 ^ (2 ^ q) = 1 + 2 ^ (q + 2) * c := by
  induction q with
  | zero => exact ⟨1, by norm_num⟩
  | succ q ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 2 ^ (q + 1) * c ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hc]; ring

lemma w_pow_period (q : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / ((4 * 2 ^ (q + 1) : ℕ) : ℂ)) ^ (5 ^ (2 ^ (q + 1))) =
      Complex.exp (2 * Real.pi * Complex.I / ((4 * 2 ^ (q + 1) : ℕ) : ℂ)) := by
  obtain ⟨c, hc⟩ := five_pow_two_pow (q + 1)
  have hprim := Complex.isPrimitiveRoot_exp (4 * 2 ^ (q + 1)) (by positivity)
  rw [hc, pow_add, pow_one, pow_mul]
  have : (4 * 2 ^ (q + 1) : ℕ) = 2 ^ (q + 1 + 2) := by ring
  rw [← this, hprim.pow_eq_one, one_pow, mul_one]

lemma e_step (r kk j : ℕ) (hr : 0 < r) :
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (kk : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (kk : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (kk : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

lemma e_period (r kk : ℕ) (hr : 0 < r) :
    Complex.exp (((-2 * Real.pi * (r : ℝ) * (kk : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(kk : ℤ), ?_⟩
  push_cast
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma e_zero (r kk : ℕ) :
    Complex.exp (((-2 * Real.pi * ((0 : ℕ) : ℝ) * (kk : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
  simp

/-- The Fourier coefficient of the difference sequence. -/
lemma hat_formula (q kk : ℕ) :
    ∑ j ∈ Finset.range (2 ^ (q + 1)),
      ((((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * 2 ^ (q + 1) : ℕ) : ℂ)) ^ (5 ^ (j + 1))‖ -
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * 2 ^ (q + 1) : ℕ) : ℂ)) ^ (5 ^ j)‖) /
        Real.log 2 : ℝ) : ℂ) *
        Complex.exp (((-2 * Real.pi * (j : ℝ) * (kk : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
    (Complex.exp (((2 * Real.pi * (kk : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) - 1) /
      (Real.log 2 : ℂ) * logSum q kk := by
  set r := 2 ^ (q + 1) with hr
  have hr0 : 0 < r := by positivity
  set w := Complex.exp (2 * Real.pi * Complex.I / ((4 * r : ℕ) : ℂ)) with hw
  set f : ℕ → ℂ := fun j => ((Real.log ‖1 - w ^ (5 ^ j)‖ : ℝ) : ℂ) with hf
  set e : ℕ → ℂ := fun j =>
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (kk : ℝ) / ((r : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) with he
  set ε := Complex.exp (((2 * Real.pi * (kk : ℝ) / ((r : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) with hε
  have hL : logSum q kk = ∑ j ∈ Finset.range r, e j * f j := by
    unfold logSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [he, hf, hw, hr]
    congr 5
    push_cast; ring
  have hfr : f r = f 0 := by
    simp only [hf, pow_zero, pow_one, hw, hr]
    rw [w_pow_period q]
  have her : e r = 1 := e_period r kk hr0
  have he0 : e 0 = 1 := e_zero r kk
  have hstep : ∀ j, e j = e (j + 1) * ε := fun j => e_step r kk j hr0
  have hshift : ∑ j ∈ Finset.range r, f (j + 1) * e j = ε * ∑ j ∈ Finset.range r, e j * f j := by
    have h1 : ∑ j ∈ Finset.range r, f (j + 1) * e j =
        ε * ∑ j ∈ Finset.range r, (f (j + 1) * e (j + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hstep j]; ring
    have h2 := Finset.sum_range_succ' (fun j => f j * e j) r
    have h3 := Finset.sum_range_succ (fun j => f j * e j) r
    rw [h1]
    congr 1
    have : ∑ j ∈ Finset.range r, f (j + 1) * e (j + 1) =
        ∑ j ∈ Finset.range r, f j * e j + f r * e r - f 0 * e 0 := by
      rw [← h3, h2]; ring
    rw [this, hfr, her, he0]
    simp only [mul_one, add_sub_cancel_right]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hL]
  have hlog : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have : ∀ j ∈ Finset.range r,
      ((((Real.log ‖1 - w ^ (5 ^ (j + 1))‖ - Real.log ‖1 - w ^ (5 ^ j)‖) / Real.log 2 : ℝ) : ℂ) *
        e j) = (f (j + 1) * e j - e j * f j) / (Real.log 2 : ℂ) := by
    intro j _
    simp only [hf]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_sub_distrib, hshift]
  field_simp

end CKKSL41

namespace CKKSL41

open Complex CKKSPrecision.FourierUnits CKKSPrecision.FourierUnits.Spectral

lemma pow_two_succ (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    ∃ q : ℕ, (r : ℕ) = 2 ^ (q + 1) := by
  obtain ⟨q, hq⟩ := hp
  rcases q with _ | q
  · simp only [pow_zero] at hq; omega
  · exact ⟨q, hq⟩

lemma fourier_ell (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (q : ℕ)
    (hq : (r : ℕ) = 2 ^ (q + 1)) (k : Fin (r : ℕ)) :
    CKKSPrecision.FourierUnits.fourier r (fun j => (ell r j : ℂ)) k =
      (Complex.exp (((2 * Real.pi * (k.val : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) - 1) /
        (Real.log 2 : ℂ) * logSum q k.val := by
  unfold CKKSPrecision.FourierUnits.fourier
  simp_rw [CKKSPrecision.FourierUnits.Aux.ell_eq r hr hp]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ((((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ (j + 1))‖ -
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ j)‖) /
        Real.log 2 : ℝ) : ℂ) *
        Complex.exp (((-2 * Real.pi * (j : ℝ) * (k.val : ℝ) / ((r : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)))]
  generalize k.val = kk
  rw [hq]
  exact hat_formula q kk

lemma exp_ne_one (n kk : ℕ) (h0 : 0 < kk) (h1 : kk < n) :
    Complex.exp (((2 * Real.pi * (kk : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hn : (0 : ℝ) < n := by exact_mod_cast (h0.trans h1)
  have h2 : (2 * Real.pi * (kk : ℝ) / (n : ℝ)) = m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : (kk : ℝ) = m * n := by
    field_simp at h2
    nlinarith [Real.pi_pos]
  have h4 : (kk : ℤ) = m * n := by exact_mod_cast h3
  have hkpos : (0 : ℤ) < kk := by exact_mod_cast h0
  have hklt : (kk : ℤ) < n := by exact_mod_cast h1
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · nlinarith
  · subst hm0; simp at h4; omega
  · nlinarith

lemma conjugateLogs_eq (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (k j : Fin (r : ℕ)) : conjugateLogs r k j = ell r (j + k) := by
  unfold conjugateLogs ell slotLog Log
  have := CKKSPrecision.FourierUnits.Aux.slots_tau_zpow r hr hp (k.val : ℤ) j (j + k) (by
    rw [Fin.val_add]; push_cast; exact Int.mod_modEq _ _)
    (initialUnit r)
  rw [zpow_natCast] at this
  rw [this]

end CKKSL41

theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ))
    (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    Submodule.span ℝ (Set.range (CKKSPrecision.FourierUnits.conjugateLogs r)) =
        CKKSPrecision.FourierUnits.H (Fin (r : ℕ)) ∧
      CKKSPrecision.FourierUnits.fourier r (fun j => (CKKSPrecision.FourierUnits.ell r j : ℂ)) ⟨0, r.pos⟩ = 0 ∧
      ∀ k : Fin (r : ℕ), 0 < k.val →
        CKKSPrecision.FourierUnits.fourier r (fun j => (CKKSPrecision.FourierUnits.ell r j : ℂ)) k ≠ 0 := by
  open CKKSPrecision.FourierUnits CKKSL41 in
  obtain ⟨q, hq⟩ := pow_two_succ r hr hp
  have hne : ∀ k : Fin (r : ℕ), 0 < k.val → CKKSPrecision.FourierUnits.fourier r (fun j => (ell r j : ℂ)) k ≠ 0 := by
    intro k hk
    rw [fourier_ell r hr hp q hq k]
    have hlog : (Real.log 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hk2 : k.val < 2 ^ (q + 1) := hq ▸ k.isLt
    refine mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (exp_ne_one _ _ hk hk2)) hlog) ?_
    exact CKKSPrecision.FourierUnits.Spectral.logSum_ne_zero q k.val hk hk2
  refine ⟨?_, ?_, hne⟩
  · -- spanning
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show ∑ j, conjugateLogs r k j = 0
      simp_rw [conjugateLogs_eq r hr hp k]
      rw [show (∑ x, ell r (x + k)) = ∑ x, ell r x from
        Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)]
      have h0 := fourier_ell r hr hp q hq ⟨0, r.pos⟩
      have h1 : CKKSPrecision.FourierUnits.fourier r (fun j => (ell r j : ℂ)) ⟨0, r.pos⟩ =
          ((∑ j, ell r j : ℝ) : ℂ) := by
        unfold CKKSPrecision.FourierUnits.fourier; push_cast; simp
      rw [h1] at h0
      simp at h0
      exact_mod_cast h0
    · intro t ht
      obtain ⟨_, hsol⟩ := CKKSPrecision.FourierUnits.Aux.circulant_solve r (ell r) hne t ht
      set a := fun k : Fin (r : ℕ) => (inverseFourier r (fun k => if k.val = 0 then 0 else
        CKKSPrecision.FourierUnits.fourier r (fun i => (t i : ℂ)) k / CKKSPrecision.FourierUnits.fourier r (fun i => (ell r i : ℂ)) k) k).re
      have : t = ∑ k, a k • conjugateLogs r (-k) := by
        funext j
        rw [← hsol j, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Pi.smul_apply, smul_eq_mul, conjugateLogs_eq r hr hp, a, sub_eq_add_neg]
        ring
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨-k, rfl⟩)
  · have h0 := fourier_ell r hr hp q hq ⟨0, r.pos⟩
    simpa using h0
