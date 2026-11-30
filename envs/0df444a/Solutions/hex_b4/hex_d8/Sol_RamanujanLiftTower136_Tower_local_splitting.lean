-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.local_splitting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:32:58.906216+00:00
-- url     : https://prove2.me/submissions/58b985b6-0e18-4c32-9da8-8f5d635dbfbf

import Mathlib
import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
open WithZero Filter Topology

section Hensel
variable {K : Type*} [Field K] [Valued K ℤᵐ⁰]

lemma vK_two_le_one : Valued.v (2 : K) ≤ 1 := by
  rw [show (2:K) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (by simp)

lemma zm_eventually_lt (C ε : ℤᵐ⁰) (hε : ε ≠ 0) : ∃ N : ℕ, ∀ n ≥ N, C * exp (-(n:ℤ)) < ε := by
  by_cases hC : C = 0
  · exact ⟨0, fun n _ => by simpa [hC] using zero_lt_iff.2 hε⟩
  refine ⟨(log C - log ε + 1).toNat, fun n hn => ?_⟩
  rw [← exp_log hC, ← exp_log hε, ← exp_add, exp_lt_exp]
  have := Int.self_le_toNat (log C - log ε + 1)
  omega

noncomputable def newton (c a : K) : ℕ → K
  | 0 => a
  | n+1 => newton c a n - (newton c a n ^ 2 - c) / (2 * newton c a n)

lemma newton_inv (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (n : ℕ) :
    Valued.v (newton c a n) = Valued.v a ∧
    Valued.v (newton c a n ^ 2 - c) ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1)) := by
  have hρ : Valued.v (2*a)^2 ≠ 0 :=
    pow_ne_zero _ (by rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [newton, Nat.cast_zero, zero_add]
    rw [← lt_mul_exp_iff_le (mul_ne_zero hρ exp_ne_zero), mul_assoc, ← exp_add]; simpa using h
  | succ n ih =>
    obtain ⟨hv, he⟩ := ih
    set x := newton c a n with hx
    set e := x ^ 2 - c with he_def
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact ha ((map_eq_zero _).1 hv.symm)
    have h2x : Valued.v (2*x) = Valued.v (2*a) := by rw [map_mul, map_mul, hv]
    have hstep : newton c a (n+1) = x - e / (2*x) := rfl
    have hsq : newton c a (n+1) ^ 2 - c = e^2 / (2*x)^2 := by
      rw [hstep]; field_simp; ring
    have hv2 : Valued.v (2:K) ≤ 1 := vK_two_le_one
    have hcorr : Valued.v (e / (2*x)) < Valued.v x := by
      rw [map_div₀, h2x, hv]
      have hpos : 0 < Valued.v (2*a) := zero_lt_iff.2 (by
        rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
      rw [div_lt_iff₀ hpos]
      calc Valued.v e ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1)) := he
        _ < Valued.v (2*a)^2 := by
          conv_rhs => rw [← mul_one (Valued.v (2*a)^2)]
          exact mul_lt_mul_of_pos_left (by rw [← exp_zero, exp_lt_exp]; omega) (zero_lt_iff.2 hρ)
        _ = Valued.v (2*a) * Valued.v (2*a) := sq _
        _ ≤ Valued.v a * Valued.v (2*a) := by
          refine mul_le_mul' ?_ le_rfl
          rw [map_mul]; exact (mul_le_mul' hv2 le_rfl).trans (by rw [one_mul])
    refine ⟨?_, ?_⟩
    · rw [hstep, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left, hv]
      rw [Valuation.map_neg]; exact hcorr
    · rw [hsq, map_div₀, map_pow, map_pow, h2x]
      rw [div_le_iff₀ (zero_lt_iff.2 hρ)]
      calc Valued.v e ^ 2 ≤ (Valued.v (2*a)^2 * exp (-((n:ℤ)+1)))^2 := pow_le_pow_left₀ zero_le he 2
        _ = Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2 * exp (-(n:ℤ)) := by
          rw [mul_pow, ← exp_nsmul, mul_assoc (Valued.v (2*a)^2 * exp _), mul_mul_mul_comm, ← exp_add]
          congr 1
          · exact pow_two _
          · congr 1; rw [nsmul_eq_mul]; push_cast; ring
        _ ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2 := by
          conv_rhs => rw [← mul_one (Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2)]
          exact mul_le_mul' le_rfl (by rw [← exp_zero, exp_le_exp]; omega)
        _ = _ := by push_cast; ring_nf

lemma newton_step (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (n : ℕ) :
    Valued.v (newton c a (n+1) - newton c a n) ≤ Valued.v (2*a) * exp (-((n:ℤ)+1)) := by
  obtain ⟨hv, he⟩ := newton_inv c a ha h2 h n
  have hpos : 0 < Valued.v (2*a) := zero_lt_iff.2 (by
    rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
  have : newton c a (n+1) - newton c a n =
      -((newton c a n ^ 2 - c) / (2 * newton c a n)) := by
    rw [show newton c a (n+1) = newton c a n - (newton c a n ^ 2 - c) / (2 * newton c a n) from rfl]
    ring
  rw [this, Valuation.map_neg, map_div₀, map_mul, hv, ← map_mul, div_le_iff₀ hpos]
  calc _ ≤ _ := he
    _ = _ := by rw [pow_two, mul_right_comm]

lemma newton_tail (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (N m : ℕ) :
    Valued.v (newton c a (N+m) - newton c a N) ≤ Valued.v (2*a) * exp (-((N:ℤ)+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show newton c a (N + (m+1)) - newton c a N =
      (newton c a (N+m+1) - newton c a (N+m)) + (newton c a (N+m) - newton c a N) by
        rw [← add_assoc]; ring]
    refine Valuation.map_add_le _ ((newton_step c a ha h2 h (N+m)).trans ?_) ih
    exact mul_le_mul' le_rfl (by rw [exp_le_exp]; push_cast; omega)

open MonoidWithZeroHom.ValueGroup₀ in
lemma embedding_unit_ne_zero (γ : (MonoidWithZeroHom.ValueGroup₀
    (.ofClass (Valued.v : Valuation K ℤᵐ⁰)))ˣ) : embedding γ.1 ≠ 0 := by
  intro h0
  exact γ.ne_zero (embedding_strictMono.injective (h0.trans (map_zero _).symm))

lemma newton_cauchy (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) : CauchySeq (newton c a) := by
  rw [CauchySeq, Valued.cauchy_iff]
  refine ⟨inferInstance, fun γ => ?_⟩
  obtain ⟨N, hN⟩ := zm_eventually_lt (Valued.v (2*a) * exp (-1)) _ (embedding_unit_ne_zero γ)
  refine ⟨newton c a '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
  rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hb : ∀ k ≥ N, Valued.v (newton c a k - newton c a N) ≤ Valued.v (2*a) * exp (-((N:ℤ)+1)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact newton_tail c a ha h2 h N j
  have hlt : Valued.v (2*a) * exp (-((N:ℤ)+1)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    have := hN N le_rfl
    rwa [mul_assoc, ← exp_add, show (-1 : ℤ) + -(N:ℤ) = -((N:ℤ)+1) by ring] at this
  rw [show newton c a n - newton c a m = (newton c a n - newton c a N) - (newton c a m - newton c a N) by ring]
  exact lt_of_le_of_lt (Valuation.map_sub_le _ (hb n hn) (hb m hm)) hlt

theorem exists_sqrt_of_approx [CompleteSpace K] (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) : ∃ x : K, x ^ 2 = c := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (newton_cauchy c a ha h2 h)
  refine ⟨L, ?_⟩
  have h1 : Tendsto (fun n => newton c a n ^ 2 - c) atTop (𝓝 (L^2 - c)) :=
    (hL.pow 2).sub tendsto_const_nhds
  have h0 : Tendsto (fun n => newton c a n ^ 2 - c) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := zm_eventually_lt (Valued.v (2*a)^2 * exp (-1)) _ (embedding_unit_ne_zero γ)
    filter_upwards [Filter.Ici_mem_atTop N] with n hn
    show _ < _
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt (newton_inv c a ha h2 h n).2 ?_
    have := hN n hn
    rwa [mul_assoc, ← exp_add, show (-1 : ℤ) + -(n:ℤ) = -((n:ℤ)+1) by ring] at this
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h0)

end Hensel
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero Polynomial
open scoped Quaternion

section Split
variable {K : Type*} [Field K]

def splitBasis (x y : K) (h : x^2 + 3*y^2 = -1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) (-1 : K) 0 (-3) where
  i := !![x, 3*y; y, -x]
  j := !![0, -3; 1, 0]
  k := !![x, 3*y; y, -x] * !![0, -3; 1, 0]
  i_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination h
  j_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  i_mul_j := rfl
  j_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma splitBasis_injective (x y : K) (h : x^2 + 3*y^2 = -1) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    Function.Injective (splitBasis x y h).liftHom := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have e : ∀ i j, (splitBasis x y h).liftHom q i j = 0 := fun i j => by rw [hq]; rfl
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [QuaternionAlgebra.Basis.lift, splitBasis,
    Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
  have h6 : (6:K) ≠ 0 := by
    rw [show (6:K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hi : q.imI = 0 := by
    have : 2 * q.imI = 0 := by
      linear_combination (-x)*e00 + x*e11 - y*e01 - 3*y*e10 + 2*q.imI*h
    exact (mul_eq_zero.1 this).resolve_left h2
  have hk : q.imK = 0 := by
    have : 6 * q.imK = 0 := by
      linear_combination (-3*y)*e00 + 3*y*e11 + x*e01 + 3*x*e10 + 6*q.imK*h
    exact (mul_eq_zero.1 this).resolve_left h6
  have hj : q.imJ = 0 := by linear_combination e10 - y*hi + x*hk
  have hr : q.re = 0 := by
    have : 2 * q.re = 0 := by linear_combination e00 + e11
    exact (mul_eq_zero.1 this).resolve_left h2
  exact QuaternionAlgebra.ext hr hi hj hk

noncomputable def splitEquiv (x y : K) (h : x^2 + 3*y^2 = -1) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    ℍ[K, -1, -3] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  AlgEquiv.ofBijective (splitBasis x y h).liftHom ⟨splitBasis_injective x y h h2 h3, by
    have hinj := splitBasis_injective x y h h2 h3
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (splitBasis x y h).liftHom.toLinearMap) (by
        rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp)).1 hinj
    exact this⟩

end Split

section LocalSol
variable (R : Place)

lemma v_coe_H (k : F) : Valued.v (algebraMap F (LocalField R) k) = R.valuation F k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R k

noncomputable def ιR : OF →+* LocalField R := (algebraMap F (LocalField R)).comp (algebraMap OF F)

lemma v_ι (z : OF) : Valued.v (ιR R z) = R.intValuation z := by
  simp only [ιR, RingHom.comp_apply]; rw [v_coe_H, HeightOneSpectrum.valuation_of_algebraMap]

lemma v_ι_lt (z : OF) (hz : z ∈ R.asIdeal) : Valued.v (ιR R z) < 1 := by
  rw [v_ι]; exact (R.intValuation_lt_one_iff_mem z).2 hz

lemma v_ι_one (z : OF) (hz : z ∉ R.asIdeal) : Valued.v (ιR R z) = 1 := by
  rw [v_ι]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 hz

lemma local_nat_ne_zero (n : ℕ) (hn : n ≠ 0) : (n : LocalField R) ≠ 0 := by
  rw [show (n : LocalField R) = algebraMap F (LocalField R) (n : F) by simp]
  exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)

lemma local_two_ne : (2 : LocalField R) ≠ 0 := by exact_mod_cast local_nat_ne_zero R 2 (by norm_num)
lemma local_three_ne : (3 : LocalField R) ≠ 0 := by exact_mod_cast local_nat_ne_zero R 3 (by norm_num)

lemma r_sq_H : r ^ 2 = 17 := by
  unfold r; rw [pow_two]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

lemma local_sol_two (h2 : (2:OF) ∈ R.asIdeal) : ∃ x y : LocalField R, x^2 + 3*y^2 = -1 := by
  have hv2 : Valued.v (2 : LocalField R) < 1 := by
    have := v_ι_lt R 2 h2; rwa [map_ofNat] at this
  have hv0 : Valued.v (2 : LocalField R) ≠ 0 := (_root_.map_ne_zero _).2 (local_two_ne R)
  obtain ⟨z, hz⟩ := exists_sqrt_of_approx (-15 : LocalField R) 1 one_ne_zero (local_two_ne R) (by
    rw [show (1:LocalField R)^2 - -15 = 2^4 by norm_num, mul_one, map_pow]
    have hsq : Valued.v (2 : LocalField R) ^ 2 < 1 := pow_lt_one₀ zero_le hv2 (by norm_num)
    have hpos : 0 < Valued.v (2 : LocalField R) ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hv0)
    calc Valued.v (2 : LocalField R) ^ 4 = Valued.v (2 : LocalField R) ^ 2 * Valued.v (2 : LocalField R) ^ 2 := by
          rw [← pow_add]
      _ < Valued.v (2 : LocalField R) ^ 2 * 1 := mul_lt_mul_of_pos_left hsq hpos
      _ = _ := mul_one _)
  refine ⟨2, z / 3, ?_⟩
  have h3 := local_three_ne R
  field_simp
  linear_combination hz

lemma local_sol_three (h2 : (2:OF) ∉ R.asIdeal) (h3 : (3:OF) ∈ R.asIdeal) :
    ∃ x y : LocalField R, x^2 + 3*y^2 = -1 := by
  have h17 : (17:OF) ∉ R.asIdeal := by
    intro h17
    have : (1:OF) ∈ R.asIdeal := by
      have := R.asIdeal.sub_mem (R.asIdeal.mul_mem_left 6 h3) h17
      norm_num at this; exact this
    exact R.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have h68 : (68:OF) ∉ R.asIdeal := by
    rw [show (68:OF) = 2 * 2 * 17 by norm_num]
    intro h; rcases R.isPrime.mem_or_mem h with h' | h'
    · rcases R.isPrime.mem_or_mem h' with h'' | h'' <;> exact h2 h''
    · exact h17 h'
  have h18 : (18:OF) ∈ R.asIdeal := by
    rw [show (18:OF) = 6 * 3 by norm_num]; exact R.asIdeal.mul_mem_left 6 h3
  set a := algebraMap F (LocalField R) r
  have ha2 : a ^ 2 = 17 := by
    simp only [a]; rw [← map_pow, r_sq_H, map_ofNat]
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at ha2; norm_num at ha2
    exact local_nat_ne_zero R 17 (by norm_num) (by exact_mod_cast ha2.symm)
  obtain ⟨z, hz⟩ := exists_sqrt_of_approx (-1 : LocalField R) a ha0 (local_two_ne R) (by
    rw [show a^2 - -1 = ιR R 18 by rw [ha2, map_ofNat]; norm_num,
      ← map_pow, show (2*a)^2 = ιR R 68 by rw [mul_pow, ha2, map_ofNat]; norm_num,
      v_ι_one R 68 h68]
    exact v_ι_lt R 18 h18)
  exact ⟨z, 0, by rw [hz]; ring⟩

lemma local_sol_gen (h2 : (2:OF) ∉ R.asIdeal) (h3 : (3:OF) ∉ R.asIdeal) :
    ∃ x y : LocalField R, x^2 + 3*y^2 = -1 := by
  have : R.asIdeal.IsMaximal := R.isPrime.isMaximal R.ne_bot
  letI : Field (OF ⧸ R.asIdeal) := Ideal.Quotient.field R.asIdeal
  have : Finite (OF ⧸ R.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot R.asIdeal R.ne_bot
  letI : Fintype (OF ⧸ R.asIdeal) := Fintype.ofFinite _
  have hmk : ∀ z : OF, Ideal.Quotient.mk R.asIdeal z = 0 ↔ z ∈ R.asIdeal :=
    fun z => Ideal.Quotient.eq_zero_iff_mem
  have h2k : (2 : OF ⧸ R.asIdeal) ≠ 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk R.asIdeal) 2, Ne, hmk]; exact h2
  have h3k : (3 : OF ⧸ R.asIdeal) ≠ 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk R.asIdeal) 3, Ne, hmk]; exact h3
  have hodd : Fintype.card (OF ⧸ R.asIdeal) % 2 = 1 := by
    have : ¬ Fintype.card (OF ⧸ R.asIdeal) % 2 = 0 := by
      rw [← FiniteField.even_card_iff_char_two]
      intro hc
      apply h2k
      have := ringChar.spec (OF ⧸ R.asIdeal) 2
      rw [hc] at this
      exact_mod_cast this.2 dvd_rfl
    omega
  have hf : (X ^ 2 : (OF ⧸ R.asIdeal)[X]).degree = 2 := by rw [degree_X_pow]; rfl
  have hg : (C 3 * X ^ 2 + C 1 : (OF ⧸ R.asIdeal)[X]).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_C_mul_X_pow 2 h3k]
    · rfl
    · exact lt_of_le_of_lt degree_C_le (by decide)
  obtain ⟨α, β, hαβ⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective β
  have hmem : x0^2 + 3*y0^2 + 1 ∈ R.asIdeal := by
    rw [← hmk]; simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hαβ
    rw [map_add, map_add, map_mul, map_pow, map_pow, map_ofNat, map_one]
    linear_combination hαβ
  have hv2 : Valued.v (2 : LocalField R) = 1 := by
    have := v_ι_one R 2 h2; rwa [map_ofNat] at this
  have hv3 : Valued.v (3 : LocalField R) = 1 := by
    have := v_ι_one R 3 h3; rwa [map_ofNat] at this
  have hlt : Valued.v (ιR R (x0^2 + 3*y0^2 + 1)) < 1 := v_ι_lt R _ hmem
  rw [show ιR R (x0^2 + 3*y0^2 + 1) = (ιR R x0)^2 + 3*(ιR R y0)^2 + 1 by
    rw [map_add, map_add, map_mul, map_pow, map_pow, map_ofNat, map_one]] at hlt
  by_cases hx0 : x0 ∈ R.asIdeal
  · have hy0 : y0 ∉ R.asIdeal := by
      intro hy0
      have h1 : (1:OF) ∈ R.asIdeal := by
        have := R.asIdeal.sub_mem hmem (R.asIdeal.add_mem (R.asIdeal.mul_mem_left (x0) hx0)
          (R.asIdeal.mul_mem_left (3*y0) hy0))
        rw [show x0 ^ 2 + 3 * y0 ^ 2 + 1 - (x0 * x0 + 3 * y0 * y0) = 1 by ring] at this
        exact this
      exact R.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hva := v_ι_one R y0 hy0
    have ha0 : ιR R y0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hva; exact zero_ne_one hva
    obtain ⟨z, hz⟩ := exists_sqrt_of_approx ((-1 - (ιR R x0)^2)/3) (ιR R y0) ha0 (local_two_ne R) (by
      rw [show (ιR R y0)^2 - (-1 - (ιR R x0)^2)/3 = ((ιR R x0)^2 + 3*(ιR R y0)^2 + 1)/3 by
        field_simp [local_three_ne R]; ring, map_div₀, hv3, div_one, map_mul, hv2, hva]
      simpa using hlt)
    refine ⟨ιR R x0, z, ?_⟩
    rw [hz]; field_simp [local_three_ne R]; ring
  · have hva := v_ι_one R x0 hx0
    have ha0 : ιR R x0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hva; exact zero_ne_one hva
    obtain ⟨z, hz⟩ := exists_sqrt_of_approx (-1 - 3*(ιR R y0)^2) (ιR R x0) ha0 (local_two_ne R) (by
      rw [show (ιR R x0)^2 - (-1 - 3*(ιR R y0)^2) = (ιR R x0)^2 + 3*(ιR R y0)^2 + 1 by ring,
        map_mul, hv2, hva]
      simpa using hlt)
    exact ⟨z, ιR R y0, by rw [hz]; ring⟩

theorem local_sol : ∃ x y : LocalField R, x^2 + 3*y^2 = -1 := by
  by_cases h2 : (2:OF) ∈ R.asIdeal
  · exact local_sol_two R h2
  by_cases h3 : (3:OF) ∈ R.asIdeal
  · exact local_sol_three R h2 h3
  · exact local_sol_gen R h2 h3

theorem local_splitting_H :
    ∀ R : Place, Nonempty (LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R)) := by
  intro R
  obtain ⟨x, y, h⟩ := local_sol R
  exact ⟨splitEquiv x y h (local_two_ne R) (local_three_ne R)⟩

end LocalSol
end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ R : Place, Nonempty (LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R)) :=
  local_splitting_H
