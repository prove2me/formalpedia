-- Prove2me | solution 1 for Gaps246.primorial_reciprocal_totient_discrepancy
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:10:49.037879+00:00
-- url     : https://prove2.me/submissions/5260453c-8e7c-41d3-be54-e7cade9f7a7d

import Mathlib
/- Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
Harmonic and Möbius lemmas adapted from PrimeGapsLib
Arithmetic/Mertens/CoprimeHarmonic and ArithmeticFunction/Estimates.
The prime-factor comparison and discrepancy assembly are new here. -/
open scoped ArithmeticFunction.Moebius Finset
open Finset
namespace ArithmeticFunction
def totAux : ArithmeticFunction ℕ where
  toFun := Nat.totient
  map_zero' := by simp


open zeta

@[simp] theorem totient_apply {n : ℕ} : totAux n = n.totient := rfl

@[aesop safe apply]
theorem isMultiplicative_totient : (totAux).IsMultiplicative := by
  simpa [IsMultiplicative] using @Nat.totient_mul

@[simp] theorem totient_mul_zeta : totAux * ζ = .id := ext fun n ↦ by
  obtain rfl | hn := eq_or_ne n 0
  · rfl
  simp +contextual [show ∀ x ∈ n.divisorsAntidiagonal, x.2 ≠ 0 by aesop,
    Nat.sum_divisorsAntidiagonal (fun d _ ↦ d.totient), Nat.sum_totient]

@[simp] theorem zeta_mul_totient : ζ * totAux = .id := by grind [totient_mul_zeta]
open Nat Moebius
theorem sum_divisors_moebius {d : ℕ} : ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
theorem sum_moebius_div_self {α : Type*} [Field α] [CharZero α] {n : ℕ} :
    ∑ d ∈ n.divisors, (μ d / d : α) = (n.totient : α) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [eq_div_iff_mul_eq (by positivity), sum_mul]
  simp_rw [div_mul_eq_mul_div₀, mul_div_assoc]
  trans ((∑ x ∈ n.divisorsAntidiagonal, μ x.1 * ArithmeticFunction.id x.2 : ℤ) : α)
  · rw [sum_divisorsAntidiagonal (μ · * ArithmeticFunction.id ·), Int.cast_sum]
    exact sum_congr rfl fun x hx ↦ by aesop
  simp_rw [← natCoe_apply, ← mul_apply, ← zeta_mul_totient, natCoe_mul, ← mul_assoc]
  simp
end ArithmeticFunction
section
open Real
namespace PrimeGaps

/-- The left-hand side sum `∑_{k ≤ Z, (k,m)=1} 1/k`, ranging over positive integers
`k` with `1 ≤ k ≤ Z` and `gcd(k, m) = 1`. -/
noncomputable def coprimeReciprocalSum (m : ℕ) (Z : ℝ) : ℝ :=
  ∑ k ∈ {k ∈ Finset.Icc 1 ⌊Z⌋₊ | Nat.Coprime k m}, (1 : ℝ) / k

/-- The harmonic partial sum `∑_{j=1}^{⌊X⌋} 1/j`, the inner sum appearing after Möbius
reindexing. -/
noncomputable def harmonicPartial (X : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / j

/-- The real cast of the rational harmonic number `harmonic N` equals the explicit partial
sum `∑_{j=1}^{N} 1/j`. -/
theorem harmonic_cast_eq_sum (N : ℕ) : (harmonic N : ℝ) = ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / j := by
  rw [harmonic_eq_sum_Icc]; push_cast; ring_nf

/-- Harmonic asymptotic at integer points: for every `N ≥ 1`,
`|harmonic N - (log N + γ)| ≤ 1/N`, with absolute constant `1`. -/
theorem harmonic_bound_int (N : ℕ) (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)| ≤ 1 / N := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n := N)
  have hseq' := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n := N)
  unfold Real.eulerMascheroniSeq Real.eulerMascheroniSeq' at *
  have hN0 : N ≠ 0 := by omega
  rw [if_neg hN0] at hseq'
  set A : ℝ := (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant with hA
  have h0A : 0 < A := by rw [hA]; linarith
  have hAupper : A < Real.log ((N : ℝ) + 1) - Real.log N := by rw [hA]; linarith
  have hlogdiff : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 / N := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((N : ℝ) + 1) / N by positivity)
    have hsub : ((N : ℝ) + 1) / N - 1 = 1 / N := by rw [div_sub_one (by positivity)]; ring_nf
    linarith
  rw [show (harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant) = A by rw [hA]; ring,
    abs_of_pos h0A]
  linarith

/-- Harmonic asymptotic at real points `X ≥ 1`:
`|harmonicPartial X - (log X + γ)| ≤ 4/X`, with absolute constant `4`. -/
theorem harmonic_bound_real (X : ℝ) (hX : 1 ≤ X) :
    |harmonicPartial X - (Real.log X + Real.eulerMascheroniConstant)| ≤ 4 / X := by
  set N : ℕ := ⌊X⌋₊ with hNdef
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0
  have hXlt : X < (N : ℝ) + 1 := by rw [hNdef]; exact_mod_cast Nat.lt_floor_add_one X
  have hHP : harmonicPartial X = (harmonic N : ℝ) := by
    rw [harmonicPartial, harmonic_cast_eq_sum]
  have hint := harmonic_bound_int N hN1
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogle : Real.log N ≤ Real.log X := Real.log_le_log hNpos hNle
  have hlogub : Real.log X - Real.log N ≤ 1 / N := by
    have hle : Real.log X ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hXpos hXlt.le
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((N : ℝ) + 1) / N by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hsub : ((N : ℝ) + 1) / N - 1 = 1 / N := by rw [div_sub_one (by positivity)]; ring_nf
    linarith
  have h2NX : X < 2 * N := by
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hNX : 1 / (N : ℝ) + 1 / (N : ℝ) ≤ 4 / X := by
    rw [show 1 / (N : ℝ) + 1 / N = 2 / N from by ring,
      show (4 : ℝ) / X = 2 / (X / 2) from by rw [div_div_eq_mul_div]; ring]
    gcongr
    linarith
  have hsplit : harmonicPartial X - (Real.log X + Real.eulerMascheroniConstant) =
      ((harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)) +
        (Real.log N - Real.log X) := by
    rw [hHP]; ring
  rw [hsplit]
  have htri : |((harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)) +
      (Real.log N - Real.log X)| ≤ |(harmonic N : ℝ) - (Real.log N +
        Real.eulerMascheroniConstant)| +
        |Real.log N - Real.log X| :=
    abs_add_le _ _
  have habs2 : |Real.log N - Real.log X| ≤ 1 / N := by rw [abs_le]; constructor <;> linarith
  linarith

/-- For positive `d`, the reciprocal sum over multiples of `d` up to `⌊Z⌋` equals
`harmonicPartial (Z / d) / d`. -/
theorem sum_one_div_filter_dvd_eq_one_div_mul_harmonicPartial (d : ℕ) (hd : 0 < d) (Z : ℝ) :
    ∑ k ∈ {k ∈ Finset.Icc 1 ⌊Z⌋₊ | d ∣ k}, (1 : ℝ) / k =
      (1 / d) * harmonicPartial (Z / d) := by
  rw [harmonicPartial, Finset.mul_sum]
  rw [show ⌊Z / (d : ℝ)⌋₊ = ⌊Z⌋₊ / d from Nat.floor_div_natCast Z d]
  refine Finset.sum_bij (fun k _ ↦ k / d) (fun k hk ↦ ?_) (fun k1 hk1 k2 hk2 heq ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨h1, h2⟩, hdvd⟩ := hk
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_div_iff hd).mpr (Nat.le_of_dvd (by omega) hdvd),
      Nat.div_le_div_right h2⟩
  · rw [Finset.mem_filter] at hk1 hk2
    have e1 := Nat.div_mul_cancel hk1.2
    have e2 := Nat.div_mul_cancel hk2.2
    rw [heq] at e1
    omega
  · rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hj2⟩ := hj
    refine ⟨d * j, ?_, Nat.mul_div_cancel_left j hd⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith [hj1, hd], ?_⟩, Dvd.intro j rfl⟩
    rw [Nat.le_div_iff_mul_le hd] at hj2
    rw [Nat.mul_comm d j]; exact hj2
  · rw [Finset.mem_filter] at hk
    obtain ⟨c, rfl⟩ := hk.2
    rw [Nat.mul_div_cancel_left _ hd]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    by_cases hc : c = 0
    · subst hc; simp
    · have hcpos : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
      field_simp

/-- Möbius reindexing of the coprime reciprocal sum: for `m ≥ 1` and any `Z`,
`coprimeReciprocalSum m Z = ∑_{d ∣ m} (μ(d)/d) · harmonicPartial (Z/d)`.

Uses the coprimality indicator `[gcd(k,m) = 1] = ∑_{d ∣ gcd(k,m)} μ(d)`, Fubini over the
finite index sets, and the per-divisor reindexing `k = d·j` from
`sum_one_div_filter_dvd_eq_one_div_mul_harmonicPartial`. -/
theorem coprime_reindex (m : ℕ) (hm : 1 ≤ m) (Z : ℝ) : coprimeReciprocalSum m Z =
      ∑ d ∈ m.divisors, ((μ d : ℝ) / d) * harmonicPartial (Z / d) := by
  have hm0 : m ≠ 0 := by omega
  rw [coprimeReciprocalSum, Finset.sum_filter]
  have hstepB : ∀ k ∈ Finset.Icc 1 ⌊Z⌋₊, (if Nat.Coprime k m then (1 : ℝ) / k else 0) =
        (∑ d ∈ ((Nat.gcd k m).divisors), (μ d : ℝ)) * ((1 : ℝ) / k) := by
    intro k hk
    have hind : ∑ d ∈ ((Nat.gcd k m).divisors), (μ d : ℝ) =
        if Nat.gcd k m = 1 then 1 else 0 := by
      have h2 := congrArg (fun z : ℤ ↦ (z : ℝ))
        (ArithmeticFunction.sum_divisors_moebius (d := Nat.gcd k m))
      push_cast at h2
      rw [h2]
    rw [hind]
    by_cases hc : Nat.Coprime k m
    · rw [if_pos hc, if_pos hc]; ring
    · rw [if_neg hc, if_neg hc]; ring
  rw [Finset.sum_congr rfl hstepB]
  have hstepC : ∀ k ∈ Finset.Icc 1 ⌊Z⌋₊,
      (∑ d ∈ ((Nat.gcd k m).divisors), (μ d : ℝ)) * ((1 : ℝ) / k) =
        (∑ d ∈ {d ∈ m.divisors | d ∣ k}, (μ d : ℝ)) * ((1 : ℝ) / k) := by
    intro k hk
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨(Nat.dvd_gcd_iff.mp hdvd).2, hm0⟩, (Nat.dvd_gcd_iff.mp hdvd).1⟩
    · rintro ⟨⟨hdm, _⟩, hdk⟩
      exact ⟨Nat.dvd_gcd hdk hdm, Nat.gcd_ne_zero_right hm0⟩
  rw [Finset.sum_congr rfl hstepC]
  have hstepD : ∀ k ∈ Finset.Icc 1 ⌊Z⌋₊,
      (∑ d ∈ {d ∈ m.divisors | d ∣ k}, (μ d : ℝ)) * ((1 : ℝ) / k) =
        ∑ d ∈ m.divisors, (if d ∣ k then (μ d : ℝ) * ((1 : ℝ) / k) else 0) := by
    intro k hk
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd ↦ by split <;> ring
  rw [Finset.sum_congr rfl hstepD, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  rw [show (∑ k ∈ {k ∈ Finset.Icc 1 ⌊Z⌋₊ | d ∣ k}, (μ d : ℝ) * ((1 : ℝ) / k)) =
      (μ d : ℝ) * ∑ k ∈ {k ∈ Finset.Icc 1 ⌊Z⌋₊ | d ∣ k}, ((1 : ℝ) / k) from by
    rw [Finset.mul_sum]]
  rw [sum_one_div_filter_dvd_eq_one_div_mul_harmonicPartial d hdpos Z]
  ring
end PrimeGaps
end
open scoped ArithmeticFunction.Moebius
open PrimeGaps
private lemma harm (m X : ℕ) (hm : 1 ≤ m) (hx : 1 ≤ X) :
    |(∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n:ℝ)) -
      (m.totient : ℝ) / m * Real.log X| ≤ 7 * m := by
  have hh := coprime_reindex m hm (X:ℝ)
  rw [coprimeReciprocalSum,Nat.floor_natCast] at hh
  rw [hh, ← ArithmeticFunction.sum_moebius_div_self, sum_mul, ← sum_sub_distrib]
  have hc : #m.divisors ≤ m := by
    have hsub : m.divisors ⊆ Icc 1 m := fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
    simpa using card_le_card hsub
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (7:ℝ)) ?_).trans ?_)
  · intro d hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hd0 := lt_of_lt_of_le zero_lt_one hd1
    have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hX := lt_of_lt_of_le zero_lt_one hx1
    have hmu : |(μ d : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    rw [← mul_sub, abs_mul, abs_div, abs_of_pos hd0]
    have hb : |harmonicPartial (X / (d:ℝ)) - Real.log X| ≤ 7 * d := by
      by_cases hl : (d:ℝ) ≤ X
      · have ht := (one_le_div hd0).mpr hl
        have h := harmonic_bound_real _ ht
        have h4 : 4 / ((X:ℝ)/d) ≤ 4 := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ht)).mpr (by linarith)
        rw [Real.log_div hX.ne' hd0.ne'] at h
        have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n := 1)
        norm_num [Real.eulerMascheroniSeq',harmonic] at hg
        have hg0 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n := 0)
        norm_num [Real.eulerMascheroniSeq,harmonic] at hg0
        rw [abs_le] at h ⊢
        constructor <;> linarith [Real.log_nonneg hd1,Real.log_le_sub_one_of_pos hd0]
      · have hz := Nat.floor_eq_zero.mpr ((div_lt_one hd0).mpr (lt_of_not_ge hl))
        simp [harmonicPartial,hz,abs_of_nonneg (Real.log_nonneg hx1)]
        linarith [Real.log_le_sub_one_of_pos hX]
    exact (mul_le_mul (div_le_div_of_nonneg_right hmu hd0.le) hb (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    gcongr
private lemma deficit (n : ℕ) (hn : 0 < n) :
    1 / (n.totient : ℝ) - 1 / (n:ℝ) ≤
      ∑ p ∈ n.primeFactors, (1 / (p:ℝ)) * (1 / (n.totient : ℝ)) := by
  have ht := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at ht
  have h (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
      1 - ∏ p ∈ s, (1 - (p:ℝ)⁻¹) ≤ ∑ p ∈ s, 1 / (p:ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hpos := hs p (mem_insert_self _ _)
      have hs' : ∀ j ∈ s, 0 < j := fun j hj => hs j (mem_insert_of_mem hj)
      have hle : ∏ j ∈ s, (1 - (j:ℝ)⁻¹) ≤ 1 := by
        apply prod_le_one
        · intro j hj
          exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hs' j hj))
        · intro j hj
          exact sub_le_self _ (by positivity)
      rw [prod_insert hp,sum_insert hp,one_div]
      nlinarith [ih hs',mul_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹) (sub_nonneg.mpr hle)]
  have he := h n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hn' : 0 < (n:ℝ) := by positivity
  have hφ : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  rw [← sum_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 / (n.totient:ℝ)))
  have heq : (∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹)) = (n.totient:ℝ) / n := by
    apply (eq_div_iff hn'.ne').mpr
    rw [mul_comm]; exact ht.symm
  rw [heq]
  field_simp
  <;> ring

open Nat in
theorem solution (q X : ℕ) (hq : 2 ≤ q) (hx : 1 ≤ X) :
    let m := primorial q
    let V := (m.totient : ℝ) / m * Real.log X
    |(∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n.totient : ℝ)) - V| ≤
      2 * V / q + 20 * (m : ℝ) := by
  classical
  intro m V
  have hm : 0 < m := primorial_pos _
  let D := (Icc 1 X).filter (fun n => n.Coprime m)
  let A := ∑ n ∈ D, 1 / (n.totient : ℝ)
  let H := ∑ n ∈ D, 1 / (n : ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have hh : |H - V| ≤ 7 * m := harm m X hm hx
  have hl : H ≤ A := by
    refine sum_le_sum fun n hn => ?_
    have hp : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)) (Nat.cast_le.mpr (Nat.totient_le _))
  have sub (n) (hn : n ∈ D) : n.primeFactors ⊆ Ioc q X := by
    intro p hp
    obtain ⟨h, hc⟩ := mem_filter.mp hn
    have hpr := prime_of_mem_primeFactors hp
    have hpd := dvd_of_mem_primeFactors hp
    refine mem_Ioc.mpr ⟨?_,(Nat.le_of_dvd (mem_Icc.mp h).1 hpd).trans (mem_Icc.mp h).2⟩
    by_contra! hle
    exact hpr.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpd hc).eq_one_of_dvd (hpr.dvd_primorial_iff.mpr hle))
  have row (p) (hp : p ∈ Ioc q X) :
      (∑ n ∈ D, if p ∈ n.primeFactors then 1 / (p:ℝ) * (1 / (n.totient:ℝ)) else 0) ≤
        (1 / ((p:ℝ)-1) - 1 / (p:ℝ)) * A := by
    have hpq := (mem_Ioc.mp hp).1
    have h1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h2 : (0:ℝ) < p := by linarith
    have h3 := sub_pos.mpr h1
    have hcoef : 1 / ((p:ℝ)-1) - 1 / (p:ℝ) = 1 / p * (1 / ((p:ℝ)-1)) := by field_simp; ring
    rw [hcoef, ← sum_filter]
    unfold A
    rw [mul_sum]
    let E := D.filter (fun n => p ∈ n.primeFactors)
    have hdiv (n) (hn : n ∈ E) := Nat.dvd_of_mem_primeFactors (mem_filter.mp hn).2
    have mem (n) (hn : n ∈ E) : n / p ∈ D := by
      obtain ⟨hh,hc⟩ := mem_filter.mp (mem_filter.mp hn).1
      have hpos := (mem_Icc.mp hh).1
      have hpd := hdiv n hn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hpd) (by omega),
        (Nat.div_le_self _ _).trans (mem_Icc.mp hh).2⟩, Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpd) hc⟩
    let f := fun j : ℕ => 1 / (p:ℝ) * (1 / ((p:ℝ)-1)) * (1 / (j.totient:ℝ))
    calc
      _ ≤ ∑ n ∈ E, f (n/p) := by
        refine sum_le_sum fun n hn => ?_
        have hpr := prime_of_mem_primeFactors (mem_filter.mp hn).2
        have hpos : 0 < n / p := (mem_Icc.mp (mem_filter.mp (mem n hn)).1).1
        have ht := Nat.totient_super_multiplicative p (n/p)
        rw [Nat.mul_div_cancel' (hdiv n hn)] at ht
        have hr : ((p:ℝ)-1) * ((n/p).totient:ℝ) ≤ (n.totient:ℝ) := by
          have he : (p.totient:ℝ) = p-1 := by rw [Nat.totient_prime hpr,Nat.cast_sub hpr.one_le,Nat.cast_one]
          rw [← he]; exact_mod_cast ht
        have htpos : (0:ℝ) < (n/p).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpos)
        unfold f
        rw [mul_assoc, one_div_mul_one_div ((p:ℝ)-1) ((n/p).totient:ℝ)]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos h3 htpos) hr) (by positivity : 0 ≤ 1 / (p:ℝ))
      _ = ∑ j ∈ E.image (fun n => n/p), f j := by
        symm
        refine sum_image ?_
        intro a ah b bh he
        exact (Nat.mul_div_cancel' (hdiv a ah)).symm.trans ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (hdiv b bh)))
      _ ≤ ∑ j ∈ D, f j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold f; positivity)
        intro j hj
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
        exact mem n hn
  have tel (Y : ℕ) (hy : q ≤ Y) :
      (∑ p ∈ Ioc q Y, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) = 1 / (q:ℝ) - 1 / (Y:ℝ) := by
    induction Y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [show Ioc q (y+1) = insert (y+1) (Ioc q y) by ext; simp; omega, sum_insert (by simp),ih]
      push_cast
      rw [add_sub_cancel_right]
      ring
  have htail : (∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) ≤ 1 / (q:ℝ) := by
    by_cases h : q ≤ X
    · rw [tel X h]; exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty_of_le (by omega : X ≤ q), sum_empty]; positivity
  have hu : A-H ≤ 1 / (q:ℝ) * A := by
    unfold A H
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ D, ∑ p ∈ Ioc q X, if p ∈ n.primeFactors then 1 / (p:ℝ) * (1 / (n.totient:ℝ)) else 0 := by
        refine sum_le_sum fun n hn => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub n hn)]
        exact deficit _ (mem_Icc.mp (mem_filter.mp hn).1).1
      _ ≤ _ := by
        rw [sum_comm]
        refine (sum_le_sum row).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right htail ha
  have hv : 0 ≤ V := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hx))
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hi : 1 / (q:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hq'
  have hi0 : 0 ≤ 1 / (q:ℝ) := by positivity
  change |A-V| ≤ _
  rw [abs_le] at hh ⊢
  rw [show 2*V/(q:ℝ) = 2*(1/q)*V by ring]
  constructor
  · nlinarith [mul_nonneg hi0 hv, Nat.cast_nonneg (α := ℝ) m]
  · have hh0 : 0 ≤ H := by unfold H; positivity
    have hstep : A ≤ 2*H := by nlinarith [mul_le_mul_of_nonneg_right hi ha]
    have hstep' := mul_le_mul_of_nonneg_left (show A ≤ 2*(V+7*m) by linarith) hi0
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) m),Nat.cast_nonneg (α := ℝ) m]
