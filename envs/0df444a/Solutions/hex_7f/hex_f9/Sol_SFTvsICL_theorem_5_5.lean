-- Prove2me | solution 1 for SFTvsICL.theorem_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:05:46.918086+00:00
-- url     : https://prove2.me/submissions/dd915613-c606-450b-9aff-583a70bb2dbf

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- First-order condition for an interior minimizer of `φ(N^α) + cN` over `N > 0`. -/
lemma foc_rpow {φ : ℝ → ℝ} {φ' α c N : ℝ} (hN : 0 < N)
    (hφ : HasDerivAt φ φ' (N ^ α))
    (hmin : ∀ N' : ℝ, 0 < N' → φ (N ^ α) + c * N ≤ φ (N' ^ α) + c * N') :
    φ' * (α * N ^ (α - 1)) + c = 0 := by
  have hd : HasDerivAt (fun x : ℝ => φ (x ^ α) + c * x) (φ' * (α * N ^ (α - 1)) + c) N := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * N ^ (α - 1)) N :=
      Real.hasDerivAt_rpow_const (Or.inl hN.ne')
    have h2 := hφ.comp N h1
    have h3 := (hasDerivAt_id N).const_mul c
    have := h2.fun_add h3
    simpa using this
  have hloc : IsLocalMin (fun x : ℝ => φ (x ^ α) + c * x) N := by
    filter_upwards [Ioi_mem_nhds hN] with x hx using hmin x hx
  exact hloc.hasDerivAt_eq_zero hd

/-- The ICL error (4.1) as a function of `s = Ñ^α`. -/
noncomputable def phiI (t : UserType) (s : ℝ) : ℝ :=
  t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) /
    (t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv) ^ 2 + (t.d - t.r) * t.tau

/-- The SFT error (4.1) as a function of `s = Ñ^α > 0`. -/
noncomputable def phiS (t : UserType) (s : ℝ) : ℝ :=
  2 * t.r * t.sigt ^ 2 * t.zeta / (s * t.zeta + 2 * t.sigt ^ 2) +
    2 * (t.d - t.r) * t.sigt ^ 2 / s

lemma zeta_pos (t : UserType) (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, hm, hp, hτ⟩ := ht
  unfold UserType.zeta
  have : 0 ≤ 2 * t.sigbar ^ 2 / t.piv := by positivity
  nlinarith [sq_nonneg t.m, mul_pos hm hm]

lemma hasDerivAt_phiI (t : UserType) (ht : IsFeasibleType t) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (phiI t) (t.r * t.sigt ^ 2 *
      (2 * t.sigbar ^ 4 * (t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv) ^ 2 -
        (2 * t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) *
          (2 * (t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv) * t.sigbar ^ 2)) /
      ((t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv) ^ 2) ^ 2) s := by
  obtain ⟨_, _, _, _, hst, _, hp, _⟩ := ht
  have hD : 0 < t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv := by positivity
  have hnum : HasDerivAt (fun s => 2 * t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv ^ 2 * t.zeta)
      (2 * t.sigbar ^ 4) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * t.sigbar ^ 4)).add_const
      (t.sigt ^ 2 * t.piv ^ 2 * t.zeta)
  have hden0 : HasDerivAt (fun s => t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv) (t.sigbar ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (t.sigbar ^ 2)).add_const (t.sigt ^ 2 * t.piv)
  have hden := hden0.fun_mul hden0
  have hq := (hnum.fun_div hden (by positivity)).const_mul (t.r * t.sigt ^ 2)
  have := hq.add_const ((t.d - t.r) * t.tau)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · ring
  · simp only [phiI]; ring

lemma hasDerivAt_phiS (t : UserType) (ht : IsFeasibleType t) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (phiS t) (-(2 * t.r * t.sigt ^ 2 * t.zeta * t.zeta) /
      (s * t.zeta + 2 * t.sigt ^ 2) ^ 2 - 2 * (t.d - t.r) * t.sigt ^ 2 / s ^ 2) s := by
  have hz := zeta_pos t ht
  obtain ⟨_, _, _, _, hst, _, hp, _⟩ := ht
  have hD : 0 < s * t.zeta + 2 * t.sigt ^ 2 := add_pos (mul_pos hs hz) (by positivity)
  have hden0 : HasDerivAt (fun s => s * t.zeta + 2 * t.sigt ^ 2) t.zeta s := by
    simpa using ((hasDerivAt_id s).mul_const t.zeta).add_const (2 * t.sigt ^ 2)
  have h1 := (hden0.fun_inv hD.ne').const_mul (2 * t.r * t.sigt ^ 2 * t.zeta)
  have h2 := ((hasDerivAt_id s).fun_inv hs.ne').const_mul (2 * (t.d - t.r) * t.sigt ^ 2)
  have := h1.fun_add h2
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [id]; field_simp; ring
  · simp only [phiS, id]; ring

lemma err41_ICL_eq (α : ℝ) (t : UserType) (N : ℝ≥0) :
    err41 α t .ICL N = ((phiI t ((N : ℝ) ^ α) : ℝ) : EReal) := rfl

lemma err41_SFT_eq (α : ℝ) (t : UserType) (N : ℝ≥0) (hN : 0 < N) :
    err41 α t .SFT N = ((phiS t ((N : ℝ) ^ α) : ℝ) : EReal) := by
  simp only [err41, phiS]
  rw [if_neg (by intro h; exact hN.ne' h.1)]

/-- ICL upper bound from the first-order condition: `R_ICL H Ñ^{1+α} ≤ α · 2rσ̃²β(t)`. -/
lemma poly_aux (A B W S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W) (hS : 0 ≤ S) :
    S * B ^ 3 + A * (W + S) * B ^ 2 ≤ (S + W) * (B + A) ^ 3 := by
  have : (S + W) * (B + A) ^ 3 - (S * B ^ 3 + A * (W + S) * B ^ 2) =
      W * B ^ 3 + (S + W) * (2 * A * B ^ 2 + 3 * A ^ 2 * B + A ^ 3) := by ring
  have : 0 ≤ W * B ^ 3 + (S + W) * (2 * A * B ^ 2 + 3 * A ^ 2 * B + A ^ 3) := by positivity
  linarith

lemma icl_bound (α : ℝ) (hα : 0 < α) (t : UserType) (ht : IsFeasibleType t) (hsb : 0 < t.sigbar)
    (RI H : ℝ) (N : ℝ≥0) (hN : 0 < N)
    (hopt : ∀ N' : ℝ≥0, err41 α t .ICL N + ((RI * (N : ℝ) * H : ℝ) : EReal) ≤
      err41 α t .ICL N' + ((RI * (N' : ℝ) * H : ℝ) : EReal)) :
    RI * H * ((N : ℝ) * (N : ℝ) ^ α) ≤ α * (2 * t.r * t.sigt ^ 2 * beta54 t) := by
  have hN' : (0 : ℝ) < N := hN
  set s := (N : ℝ) ^ α with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos hN' α
  have hmin : ∀ N' : ℝ, 0 < N' → phiI t ((N : ℝ) ^ α) + (RI * H) * N ≤
      phiI t (N' ^ α) + (RI * H) * N' := by
    intro N' hN'
    have := hopt (Real.toNNReal N')
    rw [err41_ICL_eq, err41_ICL_eq, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, Real.coe_toNNReal _ hN'.le] at this
    linarith
  have hfoc := foc_rpow hN' (hasDerivAt_phiI t ht s hs.le) hmin
  have hrp : (N : ℝ) ^ (α - 1) * N = s := by
    rw [hs_def, Real.rpow_sub_one hN'.ne']; field_simp
  obtain ⟨hd, hr0, hrd, _, hst, hm, hp, hτ⟩ := ht
  set D := t.sigbar ^ 2 * s + t.sigt ^ 2 * t.piv with hD_def
  have hD : 0 < D := by positivity
  set P := t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * D ^ 2 -
        (2 * t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) * (2 * D * t.sigbar ^ 2)) /
      (D ^ 2) ^ 2 with hP
  have key : RI * H * ((N : ℝ) * s) = α * (-P * s ^ 2) := by
    have e1 : RI * H = -(P * (α * (N : ℝ) ^ (α - 1))) := by linarith
    rw [e1]
    have : (N : ℝ) * s * (N : ℝ) ^ (α - 1) = s * s := by rw [← hrp]; ring
    linear_combination (-(P * α)) * this
  rw [key]
  apply mul_le_mul_of_nonneg_left _ hα.le
  set W := t.piv * (t.tau + t.m ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hpz : t.sigt ^ 2 * t.piv ^ 2 * t.zeta = t.sigt ^ 2 * t.piv * (W + 2 * t.sigbar ^ 2) := by
    simp only [UserType.zeta, hW]; field_simp; ring
  have hb : beta54 t = (t.sigbar ^ 2 + W) / t.sigbar ^ 2 := by
    simp only [beta54, hW]; field_simp
  rw [hP, hpz, hb]
  have hsb2 : 0 < t.sigbar ^ 2 := by positivity
  have hA : 0 ≤ t.sigt ^ 2 * t.piv := by positivity
  have hr' : 0 ≤ t.r * t.sigt ^ 2 := by positivity
  have hpa := poly_aux (t.sigt ^ 2 * t.piv) (t.sigbar ^ 2 * s) W (t.sigbar ^ 2) hA (by positivity)
    hW0 hsb2.le
  rw [show -(t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * D ^ 2 -
        (2 * t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv * (W + 2 * t.sigbar ^ 2)) *
          (2 * D * t.sigbar ^ 2)) / (D ^ 2) ^ 2) * s ^ 2 =
      2 * (t.r * t.sigt ^ 2) * (t.sigbar ^ 2 * s ^ 2 *
        (t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv * (W + t.sigbar ^ 2))) / D ^ 3 by
    rw [hD_def]; field_simp; ring]
  rw [div_le_iff₀ (by positivity), show 2 * t.r * t.sigt ^ 2 * ((t.sigbar ^ 2 + W) / t.sigbar ^ 2)
    * D ^ 3 = 2 * (t.r * t.sigt ^ 2) * ((t.sigbar ^ 2 + W) * D ^ 3 / t.sigbar ^ 2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hsb2, hD_def]
  linarith [hpa, show t.sigbar ^ 2 * s ^ 2 * (t.sigbar ^ 4 * s + t.sigt ^ 2 * t.piv * (W + t.sigbar ^ 2))
    * t.sigbar ^ 2 = t.sigbar ^ 2 * (t.sigbar ^ 2 * s) ^ 3 + t.sigt ^ 2 * t.piv * (W + t.sigbar ^ 2)
    * (t.sigbar ^ 2 * s) ^ 2 by ring]

/-- SFT lower bound from the first-order condition: `R_SFT H Ñ^{1+α} ≥ α · 2(d − r)σ̃²`. -/
lemma sft_bound (α : ℝ) (hα : 0 < α) (t : UserType) (ht : IsFeasibleType t)
    (RS H : ℝ) (N : ℝ≥0) (hN : 0 < N)
    (hopt : ∀ N' : ℝ≥0, err41 α t .SFT N + ((RS * (N : ℝ) * H : ℝ) : EReal) ≤
      err41 α t .SFT N' + ((RS * (N' : ℝ) * H : ℝ) : EReal)) :
    α * (2 * (t.d - t.r) * t.sigt ^ 2) ≤ RS * H * ((N : ℝ) * (N : ℝ) ^ α) := by
  have hN' : (0 : ℝ) < N := hN
  set s := (N : ℝ) ^ α with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos hN' α
  have hmin : ∀ N' : ℝ, 0 < N' → phiS t ((N : ℝ) ^ α) + (RS * H) * N ≤
      phiS t (N' ^ α) + (RS * H) * N' := by
    intro N' hN'
    have := hopt (Real.toNNReal N')
    rw [err41_SFT_eq α t N hN, err41_SFT_eq α t _ (by simpa using hN'), ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, Real.coe_toNNReal _ hN'.le] at this
    linarith
  have hfoc := foc_rpow hN' (hasDerivAt_phiS t ht s hs) hmin
  have hrp : (N : ℝ) ^ (α - 1) * N = s := by
    rw [hs_def, Real.rpow_sub_one hN'.ne']; field_simp
  have hz := zeta_pos t ht
  obtain ⟨hd, hr0, hrd, _, hst, hm, hp, hτ⟩ := ht
  set D := s * t.zeta + 2 * t.sigt ^ 2 with hD_def
  have hD : 0 < D := add_pos (mul_pos hs hz) (by positivity)
  set P := -(2 * t.r * t.sigt ^ 2 * t.zeta * t.zeta) / D ^ 2 -
    2 * (t.d - t.r) * t.sigt ^ 2 / s ^ 2 with hP
  have key : RS * H * ((N : ℝ) * s) = α * (-P * s ^ 2) := by
    have e1 : RS * H = -(P * (α * (N : ℝ) ^ (α - 1))) := by linarith
    rw [e1]
    have : (N : ℝ) * s * (N : ℝ) ^ (α - 1) = s * s := by rw [← hrp]; ring
    linear_combination (-(P * α)) * this
  rw [key]
  apply mul_le_mul_of_nonneg_left _ hα.le
  rw [hP]
  have e2 : -(-(2 * t.r * t.sigt ^ 2 * t.zeta * t.zeta) / D ^ 2 -
      2 * (t.d - t.r) * t.sigt ^ 2 / s ^ 2) * s ^ 2 =
      2 * t.r * t.sigt ^ 2 * t.zeta * t.zeta * s ^ 2 / D ^ 2 + 2 * (t.d - t.r) * t.sigt ^ 2 := by
    field_simp; ring
  rw [e2]
  have : 0 ≤ 2 * t.r * t.sigt ^ 2 * t.zeta * t.zeta * s ^ 2 / D ^ 2 := by positivity
  linarith

lemma assump_pow (α : ℝ) (hα : 0 < α) (RI RS x : ℝ) (hRI : 0 < RI) (hRS : 0 < RS) (hx : 0 ≤ x)
    (h : RI * x ^ (1 / α) ≤ RS) : (RI / RS) ^ α * x ≤ 1 := by
  have e : x = (x ^ α⁻¹) ^ α := (Real.rpow_inv_rpow hx hα.ne').symm
  have h1 : RI / RS * x ^ α⁻¹ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hRS]; simpa [one_div] using h
  have h0 : 0 ≤ RI / RS * x ^ α⁻¹ := by positivity
  calc (RI / RS) ^ α * x = (RI / RS * x ^ α⁻¹) ^ α := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← e]
    _ ≤ 1 ^ α := Real.rpow_le_rpow h0 h1 hα.le
    _ = 1 := Real.one_rpow α

/-- **Proposition E.1** (comparison form): under Assumption 5.4, an optimal SFT sample size at
`H` demands at least as much compute as an optimal ICL sample size at any `H' ≥ H`. -/
lemma sft_ge_icl (α : ℝ) (hα : 0 < α) (t : UserType) (ht : IsFeasibleType t)
    (hsb : 0 < t.sigbar) (hrd : t.r < t.d) (RI RS : ℝ) (hRI : 0 < RI) (hRS : 0 < RS)
    (hA : RI * (t.r * beta54 t / (t.d - t.r)) ^ (1 / α) ≤ RS)
    (H H' : ℝ) (hH : 0 < H) (hHH : H ≤ H') (NS NI : ℝ≥0)
    (hS : ∀ N' : ℝ≥0, err41 α t .SFT NS + ((RS * (NS : ℝ) * H : ℝ) : EReal) ≤
      err41 α t .SFT N' + ((RS * (N' : ℝ) * H : ℝ) : EReal))
    (hI : ∀ N' : ℝ≥0, err41 α t .ICL NI + ((RI * (NI : ℝ) * H' : ℝ) : EReal) ≤
      err41 α t .ICL N' + ((RI * (N' : ℝ) * H' : ℝ) : EReal)) :
    RI * (NI : ℝ) ≤ RS * (NS : ℝ) := by
  -- NS > 0, since the SFT error at 0 is `⊤`
  have hNS : 0 < NS := by
    rcases eq_zero_or_pos NS with h0 | h0
    · exfalso
      have := hS 1
      rw [h0] at this
      simp only [err41, NNReal.coe_one, true_and, if_pos hrd, NNReal.coe_zero] at this
      rw [EReal.top_add_coe, top_le_iff] at this
      rw [if_neg (by simp)] at this
      exact EReal.coe_ne_top _ (by rw [← EReal.coe_add] at this; exact this)
    · exact h0
  rcases eq_zero_or_pos NI with h0 | hNI
  · rw [h0]; simp; positivity
  have hb0 : 0 ≤ beta54 t := by
    unfold beta54; obtain ⟨_, _, _, _, _, _, hp, hτ⟩ := ht; positivity
  have hr0 : 0 ≤ t.r := ht.2.1
  have hst : 0 < t.sigt := ht.2.2.2.2.1
  have bI := icl_bound α hα t ht hsb RI H' NI hNI hI
  have bS := sft_bound α hα t ht RS H NS hNS hS
  have hx : 0 ≤ t.r * beta54 t / (t.d - t.r) := div_nonneg (mul_nonneg hr0 hb0) (by linarith)
  have hap := assump_pow α hα RI RS _ hRI hRS hx hA
  by_contra hlt
  push_neg at hlt
  have hNI' : (0 : ℝ) < NI := hNI
  have hNS' : (0 : ℝ) < NS := hNS
  -- NS < (RI/RS) NI
  have h1 : (NS : ℝ) < RI / RS * NI := by rw [div_mul_eq_mul_div, lt_div_iff₀ hRS]; linarith
  have h2 : (NS : ℝ) ^ α < (RI / RS * NI) ^ α := Real.rpow_lt_rpow hNS'.le h1 hα
  rw [Real.mul_rpow (by positivity) hNI'.le] at h2
  have hq : 0 < (RI / RS) ^ α := by positivity
  -- chain
  have c1 : RS * H * ((NS : ℝ) * (NS : ℝ) ^ α) <
      RS * H * ((RI / RS * NI) * ((RI / RS) ^ α * (NI : ℝ) ^ α)) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact mul_lt_mul'' h1 h2 hNS'.le (by positivity)
  have c2 : RS * H * ((RI / RS * NI) * ((RI / RS) ^ α * (NI : ℝ) ^ α)) =
      (RI / RS) ^ α * (RI * H * ((NI : ℝ) * (NI : ℝ) ^ α)) := by field_simp
  have c3 : RI * H * ((NI : ℝ) * (NI : ℝ) ^ α) ≤ RI * H' * ((NI : ℝ) * (NI : ℝ) ^ α) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hHH hRI.le
  have c4 : (RI / RS) ^ α * (α * (2 * t.r * t.sigt ^ 2 * beta54 t)) ≤
      α * (2 * (t.d - t.r) * t.sigt ^ 2) := by
    have hdr : t.d - t.r ≠ 0 := (sub_pos.mpr hrd).ne'
    have hdr' : 0 < t.d - t.r := sub_pos.mpr hrd
    calc (RI / RS) ^ α * (α * (2 * t.r * t.sigt ^ 2 * beta54 t))
        = (α * 2 * t.sigt ^ 2 * (t.d - t.r)) * ((RI / RS) ^ α * (t.r * beta54 t / (t.d - t.r))) := by
          field_simp
      _ ≤ (α * 2 * t.sigt ^ 2 * (t.d - t.r)) * 1 :=
          mul_le_mul_of_nonneg_left hap (by positivity)
      _ = α * (2 * (t.d - t.r) * t.sigt ^ 2) := by ring
  have := mul_le_mul_of_nonneg_left (c3.trans bI) hq.le
  linarith

/-- The errors (4.1) are never `⊥`: they are `⊤` or a real number. -/
lemma err41_cases (α : ℝ) (t : UserType) (a : Alg) (N : ℝ≥0) :
    err41 α t a N = ⊤ ∨ ∃ e : ℝ, err41 α t a N = (e : EReal) := by
  cases a with
  | ICL => exact Or.inr ⟨_, rfl⟩
  | SFT =>
    simp only [err41]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Revealed preference across two games (possibly with different menus and prices). -/
lemma demand_anti2 (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (M₁ M₂ : Set Alg) (hM₁ : Alg.ICL ∈ M₁) (hM₂ : Alg.ICL ∈ M₂) (R₁ R₂ : ℝ≥0)
    (hH : p₁ + h R₁ < p₂ + h R₂)
    (t : UserType) (x y : Action) (hx : x ∈ (game41 α T RI RS p₁ h M₁).BR t R₁)
    (hy : y ∈ (game41 α T RI RS p₂ h M₂).BR t R₂) (hy1 : y.1 ∈ M₁) (hx2 : x.1 ∈ M₂) :
    rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ) := by
  obtain ⟨hxm, hx⟩ := hx
  obtain ⟨hym, hy⟩ := hy
  have h1 := hx y hy1
  have h2 := hy x hx2
  have h3 := hx (Alg.ICL, 0) hM₁
  have h4 := hy (Alg.ICL, 0) hM₂
  simp only [LSCG.cost, game41] at h1 h2 h3 h4
  have fin : ∀ z : Action, ∀ q H : ℝ, err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * H) : ℝ) : EReal) →
      ∃ e : ℝ, err41 α t z.1 z.2 = (e : EReal) := by
    intro z q H hz
    rcases err41_cases α t z.1 z.2 with he | he
    · exfalso
      rw [he, EReal.top_add_coe] at hz
      simp only [err41, NNReal.coe_zero, mul_zero, zero_mul] at hz
      rw [top_le_iff, ← EReal.coe_add] at hz
      exact EReal.coe_ne_top _ hz
    · exact he
  obtain ⟨ex, hex⟩ := fin x _ _ h3
  obtain ⟨ey, hey⟩ := fin y _ _ h4
  rw [hex, hey, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

/-- Aggregation of a pointwise demand comparison into a comparison of congestion levels. -/
lemma cong_anti_gen (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (M₁ M₂ : Set Alg) (R₁ R₂ : ℝ≥0) (π₁ π₂ : Kernel UserType Action)
    (h₁ : (game41 α T RI RS p₁ h M₁).IsEquilibrium π₁ R₁)
    (h₂ : (game41 α T RI RS p₂ h M₂).IsEquilibrium π₂ R₂)
    (hcmp : ∀ᵐ t ∂T, ∀ x ∈ (game41 α T RI RS p₁ h M₁).BR t R₁,
      ∀ y ∈ (game41 α T RI RS p₂ h M₂).BR t R₂,
      rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ)) : R₂ ≤ R₁ := by
  obtain ⟨hk₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hk₂, hb₂, hc₂⟩ := h₂
  have key : ∀ᵐ t ∂T, ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t) ≤
      ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
    simp only [game41] at hb₁ hb₂
    filter_upwards [hb₁, hb₂, hcmp] with t ht₁ ht₂ htc
    set c : ℝ≥0∞ := ⨅ x ∈ (game41 α T RI RS p₁ h M₁).BR t R₁,
      ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) with hc
    calc ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t)
        ≤ ∫⁻ _x, c ∂(π₂ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₂] with y hy
          apply le_iInf₂
          intro x hx
          exact ENNReal.ofReal_le_ofReal (htc x hx y hy)
      _ = c := by simp
      _ = ∫⁻ _x, c ∂(π₁ t) := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₁] with x hx
          exact iInf₂_le x hx
  have : (game41 α T RI RS p₂ h M₂).congestion π₂ ≤
      (game41 α T RI RS p₁ h M₁).congestion π₁ := by
    simp only [LSCG.congestion, game41]
    exact lintegral_mono_ae key
  rw [hc₁, hc₂] at this
  exact_mod_cast this

end SFTvsICL

open SFTvsICL MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) (h54 : Assumption54 α S RI RS) :
    (∀ p : ℝ, 0 < p → ∀ (π π' : Kernel UserType Action) (R R' : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π R →
        (game41 α T RI RS p h {Alg.ICL}).IsEquilibrium π' R' → R' ≤ R) ∧
    (∀ Rfull RICL : ℝ → ℝ≥0,
      (∀ p : ℝ, 0 < p → ∃ π, (game41 α T RI RS p h Set.univ).IsEquilibrium π (Rfull p)) →
      (∀ p : ℝ, 0 < p → ∃ π, (game41 α T RI RS p h {Alg.ICL}).IsEquilibrium π (RICL p)) →
        (⨆ p : Set.Ioi (0 : ℝ), (((p : ℝ) - 1) * (RICL p : ℝ) : EReal)) ≤
          ⨆ p : Set.Ioi (0 : ℝ), (((p : ℝ) - 1) * (Rfull p : ℝ) : EReal)) := by
  have part1 : ∀ p : ℝ, 0 < p → ∀ (π π' : Kernel UserType Action) (R R' : ℝ≥0),
      (game41 α T RI RS p h Set.univ).IsEquilibrium π R →
      (game41 α T RI RS p h {Alg.ICL}).IsEquilibrium π' R' → R' ≤ R := by
    intro p hp π π' R R' hE hE'
    by_contra hlt
    push_neg at hlt
    have hH : p + h R < p + h R' := by have := hh.2.1 hlt; linarith
    have hHpos : 0 < p + h R := by have := hh.1 R; linarith
    have hSae : ∀ᵐ t ∂T, t ∈ S := ae_iff.mpr hS.2.2.2
    have := cong_anti_gen α T RI RS p p h Set.univ {Alg.ICL} R R' π π' hE hE' (by
      filter_upwards [hSae] with t htS
      intro x hx y hy
      have hy1 : y.1 = Alg.ICL := hy.1
      obtain ⟨a, N⟩ := x
      cases a with
      | ICL =>
        exact demand_anti2 α T RI RS p p h Set.univ {Alg.ICL} (Set.mem_univ _) rfl R R' hH t
          _ _ hx hy (Set.mem_univ _) rfl
      | SFT =>
        obtain ⟨b, M⟩ := y
        simp only at hy1
        subst hy1
        obtain ⟨hsb, hrd, hA⟩ := h54 t htS
        have hS' : ∀ N' : ℝ≥0, err41 α t .SFT N + ((RS * (N : ℝ) * (p + h R) : ℝ) : EReal) ≤
            err41 α t .SFT N' + ((RS * (N' : ℝ) * (p + h R) : ℝ) : EReal) := by
          intro N'
          have := hx.2 (Alg.SFT, N') (Set.mem_univ _)
          simpa [LSCG.cost, game41, rates] using this
        have hI' : ∀ N' : ℝ≥0, err41 α t .ICL M + ((RI * (M : ℝ) * (p + h R') : ℝ) : EReal) ≤
            err41 α t .ICL N' + ((RI * (N' : ℝ) * (p + h R') : ℝ) : EReal) := by
          intro N'
          have := hy.2 (Alg.ICL, N') rfl
          simpa [LSCG.cost, game41, rates] using this
        exact sft_ge_icl α hα t (hS.2.1 t htS) hsb hrd RI RS hRI (hRI.trans hRS) hA
          (p + h R) (p + h R') hHpos hH.le N M hS' hI')
    exact absurd this (not_le.mpr hlt)
  refine ⟨part1, ?_⟩
  intro Rfull RICL hF hI
  apply iSup_le
  intro p
  have hp : (0 : ℝ) < p := p.2
  rcases le_or_gt 1 (p : ℝ) with h1 | h1
  · obtain ⟨π, hπ⟩ := hF p hp
    obtain ⟨π', hπ'⟩ := hI p hp
    have hle := part1 p hp π π' _ _ hπ hπ'
    apply le_iSup_of_le p
    have : ((p : ℝ) - 1) * (RICL p : ℝ) ≤ ((p : ℝ) - 1) * (Rfull p : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by linarith)
    exact_mod_cast this
  · apply le_iSup_of_le ⟨1, Set.mem_Ioi.mpr one_pos⟩
    have : ((p : ℝ) - 1) * (RICL p : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (NNReal.coe_nonneg _)
    have h0 : (((p : ℝ) - 1) * (RICL p : ℝ) : EReal) ≤ 0 := by exact_mod_cast this
    simp only [EReal.coe_one]
    rw [show (1 - 1 : EReal) = 0 from EReal.sub_self (by decide) (by decide), zero_mul]
    exact h0
