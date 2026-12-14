-- Prove2me | solution 1 for BoundedPrimeGap.zhangLemma2_O2_dirichlet_identity
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T10:45:32.766227+00:00
-- url     : https://prove2.me/submissions/62c16956-5a77-42a8-91ab-2d098a00e7de

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour

open BoundedPrimeGap
open Filter

lemma zhangNu_le_self_of_prime {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : p.Prime) :
    zhangNu h p ≤ p := by
  unfold zhangNu
  have hpp : 0 < p := hp.pos
  have hsub : (Finset.univ.image (fun i : Fin k => h i % p)) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    obtain ⟨i, rfl⟩ := hx
    exact Nat.mod_lt _ hpp
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range p)

lemma zhangVarphi1_le_self_aux {k : ℕ} (h : Fin k → ℕ) {n : ℕ} (hn : n ≠ 0) :
    zhangVarphi1 h n ≤ n := by
  classical
  unfold zhangVarphi1
  have hprod : (∏ p ∈ n.primeFactors, zhangNu h p) ≤ ∏ p ∈ n.primeFactors, p := by
    apply Finset.prod_le_prod
    · intro p hp; exact Nat.zero_le _
    · intro p hp
      exact zhangNu_le_self_of_prime h (Nat.prime_of_mem_primeFactors hp)
  exact le_trans hprod (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))


open Complex Filter


open Complex Filter

-- φ₁ = ∏_{p|n} ν_p is multiplicative on coprime arguments
lemma zhangVarphi1_mul_coprime {k : ℕ} (h : Fin k → ℕ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    zhangVarphi1 h (m * n) = zhangVarphi1 h m * zhangVarphi1 h n := by
  unfold zhangVarphi1
  rw [Nat.primeFactors_mul hm hn]
  rw [Finset.prod_union hcop.disjoint_primeFactors]

-- f(r) = if r.Coprime d then μ(r)·φ₁(r) else 0 is multiplicative
lemma zhangA1_mul_coprime {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {m n : ℕ}
    (hcop : m.Coprime n) :
    zhangA1Series h d (m * n) = zhangA1Series h d m * zhangA1Series h d n := by
  unfold zhangA1Series
  by_cases hm0 : m = 0
  · subst m; simp
  by_cases hn0 : n = 0
  · subst n; simp
  have hcmn : (m * n).Coprime d ↔ m.Coprime d ∧ n.Coprime d := by
    constructor
    · intro H
      exact ⟨Nat.Coprime.coprime_dvd_left (dvd_mul_right m n) H,
             Nat.Coprime.coprime_dvd_left (dvd_mul_left n m) (by simpa [mul_comm] using H)⟩
    · rintro ⟨hm, hn⟩
      exact hm.mul_left hn
  have hmu : (ArithmeticFunction.moebius (m * n) : ℂ) =
      (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.2 hcop
  have hphi := zhangVarphi1_mul_coprime h hm0 hn0 hcop
  by_cases H : (m * n).Coprime d
  · have Hmn := hcmn.mp H
    simp only [hmu, hphi, Nat.cast_mul]
    rw [if_pos H, if_pos Hmn.2, if_pos Hmn.1]
    ring
  · have hnot : ¬ (m.Coprime d ∧ n.Coprime d) := by
      intro HH; exact H (hcmn.mpr HH)
    rw [if_neg H]
    by_cases hm : m.Coprime d
    · have hn' : ¬ n.Coprime d := by intro hn'; exact hnot ⟨hm, hn'⟩
      simp [hn']
    · simp [hm]

lemma zhangA1_zero {k : ℕ} (h : Fin k → ℕ) (d : ℕ) : zhangA1Series h d 0 = 0 := by
  unfold zhangA1Series
  by_cases H : (0 : ℕ).Coprime d
  · have hd : d = 1 := by simpa [Nat.coprime_zero_left] using H
    subst d
    simp
  · simp [H]

lemma zhangA1_one {k : ℕ} (h : Fin k → ℕ) (d : ℕ) : zhangA1Series h d 1 = 1 := by
  unfold zhangA1Series zhangVarphi1
  simp



lemma zhangA1_primepow {k : ℕ} (h : Fin k → ℕ) (d : ℕ)
    {p : ℕ} (hp : p.Prime) (hp_d : ¬ p ∣ d) :
    ∀ e : ℕ, zhangA1Series h d (p ^ e) =
      if e = 0 then 1 else if e = 1 then -(zhangNu h p : ℤ) else 0 := by
  classical
  intro e
  unfold zhangA1Series zhangVarphi1
  rcases e with _ | e
  · simp
  cases e with
  | zero =>
      have hcop : (p : ℕ).Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hp_d
      simp [hcop, hp, ArithmeticFunction.moebius_apply_prime hp]
  | succ e =>
      have he2 : 2 ≤ e + 1 + 1 := by omega
      have hmu : ArithmeticFunction.moebius (p ^ (e + 1 + 1)) = 0 := by
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
        intro hs
        have hdvd : p*p ∣ p^(e+1+1) := by
          calc p*p = p^2 := by ring
               _ ∣ p^(e+1+1) := pow_dvd_pow p he2
        exact (show ¬ IsUnit p by
          intro hu; exact hp.ne_one (Nat.isUnit_iff.mp hu)) (hs p hdvd)
      simp [hmu]

lemma zhangA1_local_term {k : ℕ} (h : Fin k → ℕ) (d : ℕ)
    {p : ℕ} (hp : p.Prime) (hp_d : ¬ p ∣ d) (s : ℂ) :
    ∀ e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e) =
      if e = 0 then 1 else if e = 1 then - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s) else 0 := by
  classical
  intro e
  rw [LSeries.term]
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [hp0, if_false]
  rw [zhangA1_primepow h d hp hp_d]
  rcases e with _ | e
  · simp
  cases e with
  | zero =>
      simp [Nat.cast_pow]
  | succ e =>
      simp

lemma zhangA1_local_tsum {k : ℕ} (h : Fin k → ℕ) (d : ℕ)
    {p : ℕ} (hp : p.Prime) (hp_d : ¬ p ∣ d) (s : ℂ) :
    (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)) =
      1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s) := by
  classical
  let F : ℕ → ℂ := fun e => LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)
  have hF : ∀ e, F e = if e = 0 then (1 : ℂ) else if e = 1 then - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s) else 0 := zhangA1_local_term h d hp hp_d s
  have hsupp : ∀ e, e ∉ ({0, 1} : Finset ℕ) → F e = 0 := by
    intro e he
    rw [hF e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    push_neg at he
    simp [he.1, he.2]
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
  · simp [F, hF]
    ring
  · intro b hb
    exact hsupp b hb



open Filter

lemma zhangTerm_mul_coprime {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (s : ℂ) {m n : ℕ}
    (hcop : m.Coprime n) :
    LSeries.term (zhangA1Series h d) (1 + s) (m * n) =
      LSeries.term (zhangA1Series h d) (1 + s) m *
        LSeries.term (zhangA1Series h d) (1 + s) n := by
  by_cases hm : m = 0
  · subst m; simp
  by_cases hn : n = 0
  · subst n; simp
  rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm hn)]
  rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hn]
  rw [zhangA1_mul_coprime h d hcop]
  have hcast : ((m * n : ℕ) : ℂ) = (m : ℂ) * (n : ℂ) := by norm_num
  rw [hcast]
  rw [show ((m : ℂ) * (n : ℂ)) ^ (1 + s) = (m : ℂ) ^ (1 + s) * (n : ℂ) ^ (1 + s) by
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (1 + s)]
  ring

lemma zhangTerm_summable {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (zhangA1Series h d) (1 + s) := by
  have hb : ∃ C : ℝ, ∀ n ≠ 0, ‖zhangA1Series h d n‖ ≤ C * (n : ℝ) ^ (2 - 1 : ℝ) := by
    refine ⟨1, ?_⟩
    intro n hn
    unfold zhangA1Series
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]
      have hv : ‖(zhangVarphi1 h n : ℂ)‖ ≤ (n : ℝ) := by
        rw [Complex.norm_natCast]
        exact_mod_cast zhangVarphi1_le_self_aux h hn
      have hm : |ArithmeticFunction.moebius n| ≤ (1 : ℝ) := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |ArithmeticFunction.moebius n| ≤ 1)
      have hmul := mul_le_mul hm hv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      norm_num at hmul ⊢
      exact hmul
    · simp [hn]
      positivity
  have hx : (2 : ℝ) < (1 + s).re := by change (2 : ℝ) < 1 + s.re; linarith
  exact LSeriesSummable_of_le_const_mul_rpow hx hb


open Filter Topology

/-! ## Euler-product identification (L2-DS, finite side) -/
lemma zhangA1_euler_product {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun y : ℕ => ∏ p ∈ Nat.primesBelow y,
        (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)))
      atTop
      (𝓝 (LSeries (zhangA1Series h d) (1 + s))) := by
  let f : ℕ → ℂ := LSeries.term (zhangA1Series h d) (1 + s)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, zhangA1_one]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    exact zhangTerm_mul_coprime h d s hmn
  have hfsum0 : Summable f := by
    simpa [f, LSeriesSummable] using (zhangTerm_summable h d hs)
  have hfsum : Summable fun n => ‖f n‖ := summable_norm_iff.mpr hfsum0
  simpa [f, LSeries] using EulerProduct.eulerProduct hf1 hfmul hfsum hf0

open Complex Filter Topology
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 10000

/-! ## 1. Non-vanishing of the two local factors -/

lemma zhang_u_factor_ne_zero {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1 < s.re) :
    1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s) ≠ 0 := by
  have hp_pos : 0 < p := hp.pos
  have hp_one : 1 < p := hp.one_lt
  have hnorm : ‖(zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s)‖ < 1 := by
    rw [norm_div]
    have hnu_nat : zhangNu h p ≤ p := zhangNu_le_self_of_prime h hp
    have hnu : ‖(zhangNu h p : ℂ)‖ ≤ (p : ℝ) := by
      rw [Complex.norm_natCast]
      exact_mod_cast hnu_nat
    have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_num
    have hpow : ‖(p : ℂ) ^ (1 + s)‖ = (p : ℝ) ^ (1 + s.re) := by
      rw [hcast]
      simpa using
        (norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp_pos : (0 : ℝ) < p) (1 + s))
    rw [hpow]
    have hlt : (p : ℝ) < (p : ℝ) ^ (1 + s.re) := by
      simpa [Real.rpow_one] using
        (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp_one : (1 : ℝ) < p)
          (by linarith : (1 : ℝ) < 1 + s.re))
    exact (div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hp_pos : (0 : ℝ) < p) _)).2
      (lt_of_le_of_lt hnu hlt)
  intro hz
  have heq : (1 : ℂ) = (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s) := sub_eq_zero.mp hz
  have hn := congrArg norm heq
  simp only [norm_one] at hn
  linarith

lemma zhang_q_factor_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (1 : ℂ) - 1 / (p : ℂ) ^ (1 + s) ≠ 0 := by
  have hp_pos : 0 < p := hp.pos
  have hp_one : 1 < p := hp.one_lt
  have hnorm : ‖(1 : ℂ) / (p : ℂ) ^ (1 + s)‖ < 1 := by
    rw [norm_div, norm_one]
    have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_num
    have hpow : ‖(p : ℂ) ^ (1 + s)‖ = (p : ℝ) ^ (1 + s.re) := by
      rw [hcast]
      simpa using
        (norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp_pos : (0 : ℝ) < p) (1 + s))
    rw [hpow]
    have hlt : (1 : ℝ) < (p : ℝ) ^ (1 + s.re) := by
      exact Real.one_lt_rpow (by exact_mod_cast hp_one : (1 : ℝ) < p)
        (by linarith : (0 : ℝ) < 1 + s.re)
    exact (div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hp_pos : (0 : ℝ) < p) _)).2 hlt
  intro hz
  have heq : (1 : ℂ) = (1 : ℂ) / (p : ℂ) ^ (1 + s) := sub_eq_zero.mp hz
  have hn := congrArg norm heq
  simp only [norm_one] at hn
  linarith

/-! ## 2. Local Euler factors of `A₁(d)` -/

/-- The local factor `1 - ν_p/p^(1+s)` used in the paper. -/
noncomputable def zhangUFactor {k : ℕ} (h : Fin k → ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s)

/-- The ζ local factor `1 - 1/p^(1+s)`. -/
noncomputable def zhangQFactor (s : ℂ) (p : ℕ) : ℂ :=
  1 - (1 : ℂ) / (p : ℂ) ^ (1 + s)

/-- At a prime dividing the modulus, all higher prime powers are killed by
    coprimality with `d`, so the local Euler factor is exactly `1`. -/
lemma zhangA1_local_tsum_of_dvd {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ d) (s : ℂ) :
    (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)) = 1 := by
  classical
  let F : ℕ → ℂ := fun e => LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)
  have hF0 : F 0 = 1 := by
    simp [F, zhangA1_one]
  have hFpos : ∀ e, 0 < e → F e = 0 := by
    intro e he
    have hpne : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
    dsimp [F]
    rw [LSeries.term_of_ne_zero hpne]
    unfold zhangA1Series
    have hnot : ¬ (p ^ e).Coprime d := by
      intro hc
      have hp_dvd_pe : p ∣ p ^ e := by
        cases e with
        | zero => omega
        | succ e => simp [pow_succ]
      have hcop_p : p.Coprime d := Nat.Coprime.coprime_dvd_left hp_dvd_pe hc
      exact (hp.coprime_iff_not_dvd.mp hcop_p) hpd
    simp [hnot]
  rw [tsum_eq_single 0]
  · exact hF0
  · intro b hb
    exact hFpos b (Nat.pos_of_ne_zero hb)

/-- The local factor of `A₁(d)` at every prime, completed from
    `zhangA1_local_tsum` (the `p ∤ d` case) and `zhangA1_local_tsum_of_dvd`. -/
lemma zhangA1_local_factor {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)) =
      if p.Coprime d then zhangUFactor h s p else 1 := by
  by_cases hcop : p.Coprime d
  · have hpnd : ¬ p ∣ d := hp.coprime_iff_not_dvd.mp hcop
    rw [if_pos hcop]
    simpa [zhangUFactor] using zhangA1_local_tsum h d hp hpnd s
  · rw [if_neg hcop]
    exact zhangA1_local_tsum_of_dvd h d hp
      (by simpa using (hp.coprime_iff_not_dvd.not.mp hcop)) s

/-! ## 3. Exact finite identification -/

lemma zhangG1Truncated_split {k : ℕ} (h : Fin k → ℕ) (y : ℕ) (s : ℂ) :
    zhangG1Truncated h y s =
      (∏ p ∈ Nat.primesBelow y, zhangUFactor h s p) *
        (∏ p ∈ Nat.primesBelow y, (zhangQFactor s p ^ zhangK)⁻¹) := by
  rw [Nat.primesBelow_eq_filter_range]
  simp [zhangG1Truncated, zhangUFactor, zhangQFactor, Finset.prod_mul_distrib]

/-- The finitely many primes dividing `d` lie below every sufficiently large
    truncation level. -/
lemma zhang_primeFactors_subset_eventually {d : ℕ} :
    ∀ᶠ y : ℕ in atTop, d.primeFactors ⊆ Nat.primesBelow y := by
  refine eventually_atTop.2 ⟨d + 1, ?_⟩
  intro y hy p hp
  have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hd0 : d ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hpd_le : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
  rw [Nat.mem_primesBelow]
  exact ⟨lt_of_le_of_lt hpd_le (lt_of_lt_of_le (Nat.lt_succ_self d) hy), hpprime⟩

/-- Cancellation of `θ₁(d,s) = ∏_{p|d} (1-ν_p/p^(1+s))⁻¹` against the primes
    dividing `d` inside the truncated `G₁`. -/
lemma zhangTheta1_mul_local_factors {k : ℕ} (h : Fin k → ℕ) (d y : ℕ) {s : ℂ}
    (hs : 1 < s.re) (hsub : d.primeFactors ⊆ Nat.primesBelow y) :
    zhangTheta1Local h d s * (∏ p ∈ Nat.primesBelow y, zhangUFactor h s p) =
      ∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p := by
  classical
  rw [zhangTheta1Local]
  have hne : ∀ p ∈ d.primeFactors, zhangUFactor h s p ≠ 0 := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    simpa [zhangUFactor] using zhang_u_factor_ne_zero h hpp hs
  calc
    (∏ p ∈ d.primeFactors, (1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s))⁻¹) *
        (∏ p ∈ Nat.primesBelow y, zhangUFactor h s p)
        = (∏ p ∈ d.primeFactors, (zhangUFactor h s p)⁻¹) *
            ((∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p) *
              (∏ p ∈ d.primeFactors, zhangUFactor h s p)) := by
              simp only [zhangUFactor]
              rw [← Finset.prod_sdiff hsub]
    _ = (∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p) *
          ((∏ p ∈ d.primeFactors, (zhangUFactor h s p)⁻¹) *
            (∏ p ∈ d.primeFactors, zhangUFactor h s p)) := by ring
    _ = ∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p := by
          have hcancel :
              (∏ p ∈ d.primeFactors, (zhangUFactor h s p)⁻¹) *
                (∏ p ∈ d.primeFactors, zhangUFactor h s p) = 1 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro p hp
            exact inv_mul_cancel₀ (hne p hp)
          rw [hcancel, mul_one]

/-- The finite product of local Euler factors of `A₁(d)` equals the product of
    the `u_p` over primes below `y` that do not divide `d`. -/
lemma zhangA1_finite_product_eq_local_product {k : ℕ} (h : Fin k → ℕ) (d y : ℕ)
    (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    (∏ p ∈ Nat.primesBelow y,
        (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e))) =
      ∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p := by
  classical
  have hset : (Nat.primesBelow y).filter (fun p => p.Coprime d) =
      Nat.primesBelow y \ d.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hpy, hcop⟩
      refine ⟨hpy, ?_⟩
      intro hpf
      have hpd : p ∣ d := (Nat.mem_primeFactors.mp hpf).2.1
      exact ((Nat.prime_of_mem_primesBelow hpy).coprime_iff_not_dvd.mp hcop) hpd
    · rintro ⟨hpy, hnpf⟩
      refine ⟨hpy, ?_⟩
      by_contra hcop
      have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpy
      have hpd : p ∣ d := by simpa using (hpp.coprime_iff_not_dvd.not.mp hcop)
      exact hnpf (by rw [Nat.mem_primeFactors]; exact ⟨hpp, hpd, hd⟩)
  calc
    (∏ p ∈ Nat.primesBelow y,
        (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e)))
        = ∏ p ∈ Nat.primesBelow y, (if p.Coprime d then zhangUFactor h s p else 1) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [zhangA1_local_factor h d (Nat.prime_of_mem_primesBelow hp) s]
    _ = ∏ p ∈ (Nat.primesBelow y).filter (fun p => p.Coprime d), zhangUFactor h s p := by
            rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow y)
              (fun p => p.Coprime d) (fun p => if p.Coprime d then zhangUFactor h s p else 1)]
            have hfirst :
                (∏ p ∈ (Nat.primesBelow y).filter (fun p => p.Coprime d),
                    (if p.Coprime d then zhangUFactor h s p else 1)) =
                  ∏ p ∈ (Nat.primesBelow y).filter (fun p => p.Coprime d), zhangUFactor h s p := by
              apply Finset.prod_congr rfl
              intro p hp
              rw [if_pos (Finset.mem_filter.mp hp).2]
            have hsecond :
                (∏ p ∈ (Nat.primesBelow y).filter (fun p => ¬ p.Coprime d),
                    (if p.Coprime d then zhangUFactor h s p else 1)) = 1 := by
              apply Finset.prod_eq_one
              intro p hp
              rw [if_neg (Finset.mem_filter.mp hp).2]
            rw [hfirst, hsecond, mul_one]
    _ = ∏ p ∈ (Nat.primesBelow y \ d.primeFactors), zhangUFactor h s p := by rw [hset]

lemma zhang_invpow_prod (s : ℂ) (y : ℕ) :
    (∏ p ∈ Nat.primesBelow y, (zhangQFactor s p ^ zhangK)⁻¹) =
      (∏ p ∈ Nat.primesBelow y, (zhangQFactor s p)⁻¹) ^ zhangK := by
  simp [inv_pow, Finset.prod_pow]

/-- The exact algebraic identity behind (L2-DS), valid once the truncation
    level contains all prime divisors of `d`. -/
lemma zhangLemma2_O2_algebraic_identity {k : ℕ} (h : Fin k → ℕ) (d y : ℕ) (hd : d ≠ 0)
    {s : ℂ} (hs : 1 < s.re) (hsub : d.primeFactors ⊆ Nat.primesBelow y) :
    zhangTheta1Local h d s * zhangG1Truncated h y s =
      (∏ p ∈ Nat.primesBelow y,
        (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e))) *
          ((∏ p ∈ Nat.primesBelow y, (zhangQFactor s p)⁻¹) ^ zhangK) := by
  rw [zhangG1Truncated_split]
  rw [← mul_assoc]
  rw [zhangTheta1_mul_local_factors h d y hs hsub]
  rw [← zhangA1_finite_product_eq_local_product h d y hd hs]
  rw [zhang_invpow_prod s y]

/-! ## 4. The ζ-power limit -/

lemma zhang_nat_cpow_neg {p : ℕ} (s : ℂ) :
    (p : ℂ) ^ (-(1 + s)) = ((p : ℂ) ^ (1 + s))⁻¹ := by
  simpa using (cpow_neg (p : ℂ) (1 + s))

/-- The Euler product of ζ, rewritten with `zhangQFactor`. -/
lemma zhang_zeta_euler_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun y : ℕ => ∏ p ∈ Nat.primesBelow y, (zhangQFactor s p)⁻¹) atTop
      (𝓝 (riemannZeta (1 + s))) := by
  have hs' : 1 < (1 + s).re := by change (1 : ℝ) < 1 + s.re; linarith
  have hz := riemannZeta_eulerProduct (s := 1 + s) hs'
  convert hz using 1
  ext y
  apply Finset.prod_congr rfl
  intro p hp
  rw [zhang_nat_cpow_neg s]
  simp [zhangQFactor]

/-- Consequently the ζ-power correction tends to `1`. -/
lemma zhang_zeta_power_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun y : ℕ => (∏ p ∈ Nat.primesBelow y, (zhangQFactor s p)⁻¹) ^ zhangK *
        (riemannZeta (1 + s)) ^ (-(zhangK : ℤ)))
      atTop (𝓝 1) := by
  have hB := zhang_zeta_euler_limit hs
  have hpow := hB.pow zhangK
  have hconst : Tendsto (fun _ : ℕ => (riemannZeta (1 + s)) ^ (-(zhangK : ℤ))) atTop
      (𝓝 ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ)))) := tendsto_const_nhds
  have hprod := hpow.mul hconst
  have hζ : riemannZeta (1 + s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by change (1 : ℝ) < 1 + s.re; linarith)
  have hone : (riemannZeta (1 + s)) ^ zhangK *
      ((riemannZeta (1 + s)) ^ zhangK)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hζ)
  simpa [hone] using hprod

/-! ## 5. Completion of (L2-DS) -/

/-- Zhang §3 Lemma 2, equation (L2-DS), completed.

    Two corrections to the earlier interface statement are mathematical, not
    cosmetic:
      * `1 < s.re` is the half-plane of absolute convergence of
        `Σ μ(r)φ₁(r) r^(-1-s)` (the coefficients satisfy `|μφ₁(n)| ≤ n`);
      * `d ≠ 0` excludes the degenerate modulus.  For `d = 0` the Dirichlet
        series collapses to `1` while the right-hand side tends to
        `∏_p (1 - ν_p/p^(1+s))`, so the identity is false.  The paper only uses
        positive squarefree moduli `d ∣ P(x)`.
-/
theorem solution {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto
      (fun y : ℕ =>
        zhangTheta1Local h d s * zhangG1Truncated h y s *
          ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
      atTop
      (𝓝 (LSeries (zhangA1Series h d) (1 + s))) := by
  have hA := zhangA1_euler_product h d hs
  have hZ := zhang_zeta_power_limit hs
  have hprod := hA.mul hZ
  have heq : (fun y : ℕ =>
        zhangTheta1Local h d s * zhangG1Truncated h y s *
          ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ)))) =ᶠ[atTop]
      (fun y : ℕ =>
        (∏ p ∈ Nat.primesBelow y,
          (∑' e : ℕ, LSeries.term (zhangA1Series h d) (1 + s) (p ^ e))) *
          ((∏ p ∈ Nat.primesBelow y, (zhangQFactor s p)⁻¹) ^ zhangK *
            ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ)))) ) := by
    filter_upwards [zhang_primeFactors_subset_eventually (d := d)] with y hsub
    rw [zhangLemma2_O2_algebraic_identity h d y hd hs hsub]
    ring
  simpa using Tendsto.congr' heq.symm hprod

