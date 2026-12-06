-- Prove2me | solution 1 for CyclotomicRankTwoSVP.Main.syndrome_coset_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T03:41:07.21154+00:00
-- url     : https://prove2.me/submissions/79e47d93-4d7d-42b5-95fb-ee5d27db5184
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_b2.Def_CyclotomicRankTwoSVP_Main_Arithmetic
import Definitions.hex_55.hex_7a.Def_CyclotomicRankTwoSVP_Main_Counting
import Theorems.hex_2a.hex_04.Thm_CyclotomicRankTwoSVP_Main_syndrome_coset_bijection
open scoped BigOperators
open Polynomial
namespace CyclotomicRankTwoSVP.Main
variable (q : ℕ) [hq : Fact q.Prime]

instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
instance : IsCyclotomicExtension {q} ℚ (K q) := CyclotomicField.isCyclotomicExtension q ℚ

theorem zeta_prim : IsPrimitiveRoot (zeta q) q := by
  have h : zeta q = IsCyclotomicExtension.zeta q ℚ (K q) := by
    unfold zeta; rw [dif_neg (Fact.out : q.Prime).ne_zero]
  rw [h]; exact IsCyclotomicExtension.zeta_spec q ℚ (K q)

theorem hirr : Irreducible (cyclotomic q ℚ) := cyclotomic.irreducible_rat (Fact.out : q.Prime).pos

theorem zeta_pow_q : (zeta q) ^ q = 1 := (zeta_prim q).pow_eq_one

theorem emb_norm_one (σ : K q →ₐ[ℚ] ℂ) : ‖σ (zeta q)‖ = 1 :=
  ((zeta_prim q).map_of_injective σ.injective).norm'_eq_one (Fact.out : q.Prime).ne_zero

theorem emb_conj (σ : K q →ₐ[ℚ] ℂ) :
    (starRingEnd ℂ) (σ (zeta q)) = (σ (zeta q))⁻¹ :=
  (Complex.inv_eq_conj (emb_norm_one q σ)).symm

theorem finrank_Kq : Module.finrank ℚ (K q) = q - 1 := by
  rw [IsCyclotomicExtension.finrank (K q) (hirr q), Nat.totient_prime (Fact.out : q.Prime)]

theorem trace_zeta_pow (m : ℕ) :
    Algebra.trace ℚ (K q) (zeta q ^ m) = if q ∣ m then ((q : ℚ) - 1) else -1 := by
  by_cases hdvd : q ∣ m
  · rw [if_pos hdvd]
    have h1 : zeta q ^ m = 1 := (zeta_prim q).pow_eq_one_iff_dvd m |>.mpr hdvd
    rw [h1]
    have he : (1 : K q) = algebraMap ℚ (K q) 1 := by simp
    rw [he, Algebra.trace_algebraMap, finrank_Kq q, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Fact.out : q.Prime).one_le, Nat.cast_one]
  · rw [if_neg hdvd]
    have hprim : IsPrimitiveRoot (zeta q ^ m) q :=
      (zeta_prim q).pow_of_coprime m
        (((Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hdvd).symm)
    have hint : IsIntegral ℚ (zeta q ^ m) := IsIntegral.of_finite ℚ (zeta q ^ m)
    have hmin : minpoly ℚ (zeta q ^ m) = cyclotomic q ℚ :=
      (hprim.minpoly_eq_cyclotomic_of_irreducible (hirr q)).symm
    have hqge : 2 ≤ q := (Fact.out : q.Prime).two_le
    have hdeg : (cyclotomic q ℚ).natDegree = q - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime (Fact.out : q.Prime)]
    have hnc : (cyclotomic q ℚ).nextCoeff = 1 := by
      rw [Polynomial.nextCoeff, hdeg, if_neg (by omega), cyclotomic_prime ℚ q,
          Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single (q - 2)]
      · rw [Polynomial.coeff_X_pow, if_pos (by omega)]
      · intro b _ hne; rw [Polynomial.coeff_X_pow, if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hfr : Module.finrank (IntermediateField.adjoin ℚ {zeta q ^ m}) (K q) = 1 := by
      have htower := Module.finrank_mul_finrank ℚ
        (IntermediateField.adjoin ℚ {zeta q ^ m}) (K q)
      have hadj : Module.finrank ℚ (IntermediateField.adjoin ℚ {zeta q ^ m}) = q - 1 := by
        rw [IntermediateField.adjoin.finrank hint, hmin, hdeg]
      rw [hadj, finrank_Kq q] at htower
      have h2 : (q - 1) * Module.finrank (IntermediateField.adjoin ℚ {zeta q ^ m}) (K q)
          = (q - 1) * 1 := by rw [mul_one]; exact htower
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    rw [trace_eq_finrank_mul_minpoly_nextCoeff ℚ (zeta q ^ m), hmin, hfr, hnc]
    push_cast; ring


theorem inv_zeta_pow (b : ZMod q) : (zeta q ^ b.val)⁻¹ = zeta q ^ (q - b.val) := by
  have hb : b.val < q := ZMod.val_lt b
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have : b.val + (q - b.val) = q := by omega
  rw [this]; exact zeta_pow_q q

theorem trace_e (a b : ZMod q) :
    Algebra.trace ℚ (K q) (zeta q ^ a.val * (zeta q ^ b.val)⁻¹)
      = if a = b then ((q : ℚ) - 1) else -1 := by
  have ha : a.val < q := ZMod.val_lt a
  have hb : b.val < q := ZMod.val_lt b
  rw [inv_zeta_pow q b, ← pow_add, trace_zeta_pow q]
  have hiff : (q ∣ (a.val + (q - b.val))) ↔ a = b := by
    constructor
    · intro h
      obtain ⟨c, hc⟩ := h
      have hn_pos : 0 < a.val + (q - b.val) := by omega
      have hn_lt  : a.val + (q - b.val) < q * 2 := by omega
      rw [hc] at hn_pos hn_lt
      have hc2 : c < 2 := lt_of_mul_lt_mul_left hn_lt (Nat.zero_le q)
      have hc0 : c ≠ 0 := by rintro rfl; simp at hn_pos
      have hc1 : c = 1 := by omega
      rw [hc1, mul_one] at hc
      have hval : a.val = b.val := by omega
      exact ZMod.val_injective q hval
    · intro h; subst h
      have : a.val + (q - a.val) = q := by omega
      rw [this]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos (hiff.mpr hab)]
  · rw [if_neg hab, if_neg (fun h => hab (hiff.mp h))]


-- σ applied to evalZ, as a complex sum
theorem emb_evalZ (z : ZMod q → ℤ) (σ : K q →ₐ[ℚ] ℂ) :
    σ (evalZ z) = ∑ a : ZMod q, (z a : ℂ) * (σ (zeta q)) ^ a.val := by
  unfold evalZ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, map_pow, map_intCast]

-- Σ over embeddings of σ e = ↑(trace e)
theorem sum_emb (x : K q) :
    (∑ σ : K q →ₐ[ℚ] ℂ, σ x) = (algebraMap ℚ ℂ) (Algebra.trace ℚ (K q) x) :=
  (trace_eq_sum_embeddings (E := ℂ)).symm

theorem norm_identity (z : ZMod q → ℤ) :
    N (evalZ z) = (q : ℝ) * coeffNorm z - (coeffSum z : ℝ) ^ 2 := by
  -- complex key identity
  have key : (∑ σ : K q →ₐ[ℚ] ℂ, σ (evalZ z) * (starRingEnd ℂ) (σ (evalZ z)))
      = (q : ℂ) * (∑ a : ZMod q, (z a : ℂ) ^ 2)
        - (∑ a : ZMod q, (z a : ℂ)) ^ 2 := by
    -- rewrite each σ-term as double sum of traces
    have hterm : ∀ σ : K q →ₐ[ℚ] ℂ,
        σ (evalZ z) * (starRingEnd ℂ) (σ (evalZ z))
          = ∑ a : ZMod q, ∑ b : ZMod q,
              (z a : ℂ) * (z b : ℂ) * σ (zeta q ^ a.val * (zeta q ^ b.val)⁻¹) := by
      intro σ
      rw [emb_evalZ q z σ, map_sum (starRingEnd ℂ), Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ), emb_conj q σ,
          map_intCast (starRingEnd ℂ), map_mul, map_pow, map_inv₀, map_pow]
      ring
    simp only [hterm]
    -- swap sums: Σσ Σa Σb = Σa Σb Σσ
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    -- pull Σσ inside, replace with trace
    have : ∀ a b : ZMod q,
        (∑ σ : K q →ₐ[ℚ] ℂ, (z a : ℂ) * (z b : ℂ) * σ (zeta q ^ a.val * (zeta q ^ b.val)⁻¹))
          = (z a : ℂ) * (z b : ℂ) * ((if a = b then ((q : ℚ) - 1) else -1 : ℚ) : ℂ) := by
      intro a b
      rw [← Finset.mul_sum, sum_emb q, trace_e q a b]
      by_cases h : a = b <;> simp [h, map_sub, map_one] <;> push_cast <;> ring
    simp only [this]
    -- now evaluate the double sum
    have hsplit : ∀ a b : ZMod q,
        ((if a = b then ((q : ℚ) - 1) else -1 : ℚ) : ℂ)
          = (q : ℂ) * (if a = b then (1 : ℂ) else 0) - 1 := by
      intro a b; by_cases h : a = b <;> simp [h] <;> push_cast <;> ring
    simp only [hsplit]
    have hA : (∑ a : ZMod q, ∑ b : ZMod q,
          (z a : ℂ) * (z b : ℂ) * ((q : ℂ) * (if a = b then (1 : ℂ) else 0)))
        = (q : ℂ) * ∑ a : ZMod q, (z a : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]
      · simp [sq]; ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hB : (∑ a : ZMod q, ∑ b : ZMod q, (z a : ℂ) * (z b : ℂ) * (1 : ℂ))
        = (∑ a : ZMod q, (z a : ℂ)) ^ 2 := by
      simp only [mul_one, sq]
      rw [Fintype.sum_mul_sum]
    rw [← hA, ← hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    ring
  -- transfer key (ℂ) to N (ℝ)
  have hL : (∑ σ : K q →ₐ[ℚ] ℂ, σ (evalZ z) * (starRingEnd ℂ) (σ (evalZ z)))
      = ((N (evalZ z) : ℝ) : ℂ) := by
    rw [show N (evalZ z) = ∑ σ : K q →ₐ[ℚ] ℂ, ‖σ (evalZ z)‖ ^ 2 from rfl,
        Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [Complex.mul_conj]
    congr 1
    rw [sq, Complex.norm_mul_self_eq_normSq]
  rw [hL] at key
  have hcoeff : (coeffNorm z : ℂ) = ∑ a : ZMod q, (z a : ℂ) ^ 2 := by
    unfold coeffNorm; push_cast; rfl
  have hsum : (coeffSum z : ℂ) = ∑ a : ZMod q, (z a : ℂ) := by
    unfold coeffSum; push_cast; rfl
  have : ((N (evalZ z) : ℝ) : ℂ)
      = (((q : ℝ) * coeffNorm z - (coeffSum z : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [key]; push_cast [hcoeff, hsum]; ring
  exact_mod_cast this


-- coeffNorm as cast of an integer square-sum
theorem coeffNorm_cast (z : ZMod q → ℤ) :
    coeffNorm z = (((∑ a : ZMod q, (z a) ^ 2 : ℤ)) : ℝ) := by
  unfold coeffNorm; push_cast; rfl

-- The binary / non-binary norm dichotomy at fixed coefficient sum.
theorem norm_dichotomy (z : ZMod q → ℤ) (h' : ℤ) (hs : coeffSum z = h') :
    (binary z → ((Finset.univ.filter fun a => z a = 1).card : ℤ) = h' ∧
        N (evalZ z) = (h' : ℝ) * ((q : ℝ) - h')) ∧
    (¬ binary z → N (evalZ z) ≥ (h' : ℝ) * ((q : ℝ) - h') + 2 * q) := by
  have hqpos : (0 : ℝ) ≤ q := by positivity
  have hNI := norm_identity q z
  rw [coeffNorm_cast q z] at hNI
  have hcs : coeffSum z = ∑ a : ZMod q, z a := rfl
  have hsumh : (∑ a : ZMod q, z a) = h' := by rw [← hcs, hs]
  constructor
  · intro hbin
    have hsq : (∑ a : ZMod q, (z a) ^ 2) = ∑ a : ZMod q, z a := by
      apply Finset.sum_congr rfl; intro a _
      rcases hbin a with h | h <;> rw [h] <;> ring
    have hcard : ((Finset.univ.filter fun a => z a = 1).card : ℤ) = h' := by
      have hc : ((Finset.univ.filter fun a => z a = 1).card : ℤ)
          = ∑ a : ZMod q, z a := by
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl; intro a _
        rcases hbin a with h | h <;> simp [h]
      rw [hc, hsumh]
    refine ⟨hcard, ?_⟩
    rw [hNI, hsq, hsumh, hs]; push_cast; ring
  · intro hnb
    simp only [binary, not_forall, not_or] at hnb
    obtain ⟨a0, ha0, ha1⟩ := hnb
    have hpt : ∀ a : ZMod q, 0 ≤ (z a) ^ 2 - z a := by
      intro a; nlinarith [sq_nonneg (z a), sq_nonneg (z a - 1)]
    have ha0ge : 2 ≤ (z a0) ^ 2 - z a0 := by
      rcases lt_trichotomy (z a0) 0 with h | h | h
      · nlinarith
      · exact absurd h ha0
      · have : 2 ≤ z a0 := by omega
        nlinarith
    have key : 2 ≤ ∑ a : ZMod q, ((z a) ^ 2 - z a) :=
      calc (2 : ℤ) ≤ (z a0) ^ 2 - z a0 := ha0ge
        _ = ∑ a ∈ ({a0} : Finset (ZMod q)), ((z a) ^ 2 - z a) := by simp
        _ ≤ ∑ a : ZMod q, ((z a) ^ 2 - z a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => hpt i)
    rw [Finset.sum_sub_distrib] at key
    have hge : (∑ a : ZMod q, z a) + 2 ≤ ∑ a : ZMod q, (z a) ^ 2 := by linarith
    have hgeR : ((h' : ℝ)) + 2 ≤ (((∑ a : ZMod q, (z a) ^ 2 : ℤ)) : ℝ) := by
      have := hge; rw [hsumh] at this; exact_mod_cast this
    rw [hNI, hcs, hsumh]
    have hd : (0 : ℝ) ≤ (((∑ a : ZMod q, (z a) ^ 2 : ℤ)) : ℝ) - ((h' : ℝ) + 2) := by
      linarith [hgeR]
    nlinarith [mul_nonneg hqpos hd]

end CyclotomicRankTwoSVP.Main

open CyclotomicRankTwoSVP.Main
open scoped BigOperators

theorem solution (q k : ℕ) [Fact q.Prime]
    (hq : Odd q) (hk : 1 ≤ k) (hkq : 2 * k ≤ q) (h' : ℤ)
    (u : Fin k → ZMod q) (hu : compatible k h' u) :
    ∃ z₀ : ZMod q → ℤ, syndrome k z₀ = u ∧ coeffSum z₀ = h' ∧
      Set.BijOn (evalZ (q := q)) {z | syndrome k z = u ∧ coeffSum z = h'}
        {v | v - evalZ z₀ ∈ idealSet q k} ∧
      ∀ z : ZMod q → ℤ, syndrome k z = u → coeffSum z = h' →
        (binary z → ((Finset.univ.filter fun a => z a = 1).card : ℤ) = h' ∧
          N (evalZ z) = (h' : ℝ) * ((q : ℝ) - h')) ∧
        (¬ binary z → N (evalZ z) ≥ (h' : ℝ) * ((q : ℝ) - h') + 2 * q) := by
  obtain ⟨z₀, hsyn, hsum, hbij⟩ := syndrome_coset_bijection q k hq hk hkq h' u hu
  exact ⟨z₀, hsyn, hsum, hbij, fun z _hsyn hcs => norm_dichotomy q z h' hcs⟩
