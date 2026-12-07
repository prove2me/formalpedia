-- Prove2me | solution 2 for Erdos1950.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T01:05:55.968551+00:00
-- url     : https://prove2.me/submissions/005c9e30-ece9-443d-82fb-e3fd24cdb64b

import Mathlib
import Mathlib.NumberTheory.SelbergSieve
import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs

set_option maxHeartbeats 1800000


namespace Erdos1950

/-- Identify representations with the eligible exponents up to the binary logarithm.
This is the finite exponent range used in the moment-counting argument. -/
theorem repCount_eq_exponent_count (n : ℕ) :
    repCount n = ((Finset.range (Nat.log 2 n+1)).filter
      (fun j => 2^j ≤ n ∧ Nat.Prime (n-2^j))).card := by
  let s := (Finset.range (Nat.log 2 n+1)).filter
      (fun j => 2^j ≤ n ∧ Nat.Prime (n-2^j))
  let f : ℕ → ℕ × ℕ := fun j ↦ (j,n-2^j)
  change Set.ncard {p : ℕ × ℕ | p.2.Prime ∧ 2^p.1+p.2=n} = s.card
  have eqs : {p : ℕ × ℕ | p.2.Prime ∧ 2^p.1+p.2=n} = f '' (s : Set ℕ) := by
    ext ⟨j,p⟩
    constructor
    · rintro ⟨hp,hp'⟩
      change p.Prime at hp
      change 2^j + p = n at hp'
      have hpow : 2^j ≤ n := by omega
      have hpval : n - 2^j = p := by omega
      have hn : n ≠ 0 := by
        have := Nat.pow_pos (by decide : 0 < 2) (n := j)
        omega
      have hj : j ≤ Nat.log 2 n := by
        exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).2 hpow
      refine ⟨j, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpow, by simpa [hpval] using hp⟩
      · exact Prod.ext rfl hpval
    · rintro ⟨i,hi,hip⟩
      have ⟨_,hpow,hprime⟩ := Finset.mem_filter.mp (show i ∈ s from hi)
      change (i,n-2^i) = (j,p) at hip
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hip
      change (n-2^i).Prime ∧ 2^i + (n-2^i) = n
      exact ⟨hprime, by omega⟩
  rw [eqs, Set.ncard_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h),
    Set.ncard_coe_finset]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

def eligibleExponents (n : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 n + 1)).filter (fun j => 2^j ≤ n ∧ Nat.Prime (n-2^j))

/-- The falling factorial moment counts ordered distinct exponent tuples, exactly. -/
theorem sum_descFactorial_eq_card_exponent_tuples (s : Finset ℕ) (k : ℕ) :
    (∑ n ∈ s, (repCount n).descFactorial k) =
      Fintype.card (Σ n : ↥s, Fin k ↪ ↥(eligibleExponents n.val)) := by
  classical
  rw [Fintype.card_sigma, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [repCount_eq_exponent_count]
  rfl

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem eligibleExponents_subset_cutoff {n x : ℕ} (h : n ≤ x) :
    eligibleExponents n ⊆ Finset.range (Nat.log 2 x + 1) := by
  intro j hj
  apply Finset.mem_range.mpr
  have hh := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hl := Nat.log_mono_right (b := 2) h
  omega

/-- Swap the sum to count integers satisfying the simultaneous prime-shift
conditions for each tuple of pairwise distinct exponents. -/
noncomputable def swapExponentTupleCount (s : Finset ℕ) (x k : ℕ)
    (hs : ∀ n ∈ s, n ≤ x) :
    (Σ n : ↥s, Fin k ↪ ↥(eligibleExponents n.val)) ≃
      (Σ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
        {n : ↥s // ∀ j, (t j).val ∈ eligibleExponents n.val}) where
  toFun := fun ⟨n,t⟩ ↦
    ⟨⟨fun j ↦ ⟨(t j).val,
        eligibleExponents_subset_cutoff (hs n.val n.property) (t j).property⟩,
       fun i j h ↦ t.injective (Subtype.ext (congrArg (fun u : ↥(Finset.range (Nat.log 2 x + 1)) ↦ u.val) h))⟩,
      ⟨n, fun j ↦ (t j).property⟩⟩
  invFun := fun ⟨t,n⟩ ↦
    ⟨n.val, ⟨fun j ↦ ⟨(t j).val, n.property j⟩,
       fun i j h ↦ t.injective (Subtype.ext (congrArg (fun u : ↥(eligibleExponents n.val.val) ↦ u.val) h))⟩⟩
  left_inv := by
    rintro ⟨n,t⟩
    congr
  right_inv := by
    rintro ⟨t,n⟩
    congr

theorem sum_descFactorial_eq_sum_exponent_tuple_counts (s : Finset ℕ) (x k : ℕ)
    (hs : ∀ n ∈ s, n ≤ x) :
    (∑ n ∈ s, (repCount n).descFactorial k) =
      ∑ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
        ((s.filter (fun n ↦ ∀ j, (t j).val ∈ eligibleExponents n)).card) := by
  classical
  rw [sum_descFactorial_eq_card_exponent_tuples,
    Fintype.card_congr (swapExponentTupleCount s x k hs), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.card_subtype]
  classical
  apply Finset.card_bij (fun a _ ↦ a.val)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨a.property, (Finset.mem_filter.mp ha).2⟩
  · intro a b _ _ h
    exact Subtype.ext h
  · intro n hn
    obtain ⟨hns, ht⟩ := Finset.mem_filter.mp hn
    exact ⟨⟨n, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- A direct falling factorial version of the moment-counting step in equation (10). -/
theorem pow_le_two_pow_mul_descFactorial_add (n k : ℕ) :
    n^k ≤ 2^k * n.descFactorial k + (2*k)^k := by
  by_cases hn : n ≤ 2*k
  · exact (Nat.pow_le_pow_left hn k).trans (Nat.le_add_left _ _)
  · calc
      n^k ≤ (2 * (n + 1 - k))^k := Nat.pow_le_pow_left (by omega) k
      _ = 2^k * (n + 1 - k)^k := mul_pow _ _ _
      _ ≤ 2^k * n.descFactorial k :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)
      _ ≤ _ := Nat.le_add_right _ _

/-- It suffices to bound the number of ordered distinct tuples of representations.
The inequality holds for any finite index set and count function. -/
theorem sum_pow_le_descFactorial_moment {α : Type*} (s : Finset α)
    (f : α → ℕ) (k : ℕ) :
    (∑ a ∈ s, (f a)^k) ≤
      2^k * (∑ a ∈ s, (f a).descFactorial k) + s.card * (2*k)^k := by
  calc
    _ ≤ ∑ a ∈ s, (2^k * (f a).descFactorial k + (2*k)^k) :=
      Finset.sum_le_sum (fun a _ ↦ pow_le_two_pow_mul_descFactorial_add (f a) k)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Uniform falling factorial moments imply uniform ordinary moments on index sets
whose size is bounded by the cutoff. -/
theorem linear_moment_of_descFactorial {α : Type*} (slice : ℕ → Finset α)
    (hcard : ∀ x, (slice x).card ≤ x) (f : α → ℕ) (k : ℕ)
    (hf : ∃ C : ℝ, ∀ x : ℕ,
      (∑ a ∈ slice x, ((f a).descFactorial k : ℝ)) ≤ C * x) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ a ∈ slice x, (f a : ℝ)^k) ≤ C * x := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨(2 : ℝ)^k * C + ((2 : ℝ)*k)^k, fun x ↦ ?_⟩
  have h :=
    sum_pow_le_descFactorial_moment (slice x) f k
  have hcast : ((∑ a ∈ slice x, (f a)^k : ℕ) : ℝ) ≤
      ((2^k * (∑ a ∈ slice x, (f a).descFactorial k) +
        (slice x).card * (2*k)^k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  calc
    _ ≤ (2 : ℝ)^k * (∑ a ∈ slice x, ((f a).descFactorial k : ℝ)) +
        ((slice x).card : ℝ) * (2*k)^k := hcast
    _ ≤ (2 : ℝ)^k * (C * x) + (x : ℝ) * (2*k)^k :=
      add_le_add (mul_le_mul_of_nonneg_left (hC x) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x) (by positivity))
    _ = _ := by ring

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- A tuple can lose at most k(y+1) candidate integers when excluding
shifted primes at most y. No prime-number estimate is needed for this loss. -/
theorem card_small_shift_exceptions_le (s : Finset ℕ) {k : ℕ} (t : Fin k → ℕ) (y : ℕ) :
    (s.filter (fun n ↦ (∀ i, t i ∈ eligibleExponents n) ∧
      ∃ i, n - 2^(t i) ≤ y)).card ≤ k*(y+1) := by
  let sets : Fin k → Finset ℕ :=
    fun i ↦ (Finset.range (y+1)).image (fun p ↦ 2^(t i)+p)
  have hc : ∀ i, (sets i).card ≤ y+1 := by
    intro i
    exact (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hsub : s.filter (fun n ↦ (∀ i, t i ∈ eligibleExponents n) ∧
    ∃ i, n - 2^(t i) ≤ y) ⊆ Finset.univ.biUnion sets := by
    intro n hn
    obtain ⟨_, hall, i, hiy⟩ := Finset.mem_filter.mp hn
    have hpow : 2^(t i) ≤ n := (Finset.mem_filter.mp (hall i)).2.1
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨n-2^(t i), ?_, by omega⟩⟩
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ (Finset.univ.biUnion sets).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin k, (sets i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (y+1) := Finset.sum_le_sum (fun i _ ↦ hc i)
    _ = _ := by simp

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Summing the small-prime error over allowed distinct shifts has the
polylogarithmic factor predicted by the classical tuple bound. -/
theorem sum_small_shift_exceptions_le (s : Finset ℕ) (x k y : ℕ) :
    (∑ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
      (s.filter (fun n ↦ (∀ i, (t i).val ∈ eligibleExponents n) ∧
        ∃ i, n - 2^((t i).val) ≤ y)).card) ≤
          (Nat.log 2 x + 1)^k * (k*(y+1)) := by
  calc
    _ ≤ ∑ _ : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)), (k*(y+1)) := by
      exact Finset.sum_le_sum (fun t _ ↦ card_small_shift_exceptions_le s
        (fun i ↦ (t i).val) y)
    _ = (Nat.log 2 x + 1).descFactorial k * (k*(y+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)

end Erdos1950


namespace Erdos1950

open Filter

/-- A square-root cutoff makes the total small-prime exceptional count
admissible in the linear moment bound. -/
theorem logarithmic_sqrt_error_le_linear (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, 0 < x →
      ((Nat.log 2 x + 1)^k * (k*(x.sqrt+1)) : ℕ) ≤ C * x := by
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1))
  let B : ℕ := max 2 ⌈r⌉₊
  let C₀ : ℝ := ((Nat.log 2 B + 1)^k * (k*(B.sqrt+1)) : ℕ)
  let C₁ := (2 / Real.log 2)^k * (2*(k : ℝ))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀+C₁, fun x hxp ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by positivity
  by_cases hx : B ≤ x
  · have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxr : r ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (le_max_right 2 ⌈r⌉₊) hx)
    have hpr := hr (x : ℝ) hxr
    have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have h2x : Real.log 2 ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
    have hpw : 2^(Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have hlog := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^(Nat.log 2 x) by positivity)
      (by exact_mod_cast hpw : (2 : ℝ)^(Nat.log 2 x) ≤ x)
    rw [Real.log_pow] at hlog
    have hcount : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (x : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hl2).2
      push_cast
      nlinarith
    have hlp : Real.log (x : ℝ)^k ≤ Real.sqrt (x : ℝ) := by
      simpa [Real.rpow_natCast, Real.sqrt_eq_rpow, abs_of_nonneg hlx.le,
        abs_of_nonneg (Real.rpow_nonneg hx0 _)] using hpr
    have hsx : (x.sqrt : ℝ) ≤ Real.sqrt (x : ℝ) := by
      have hh : (x.sqrt : ℝ)^2 ≤ (x : ℝ) := by exact_mod_cast Nat.sqrt_le' x
      have hh2 := Real.sq_sqrt hx0
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    have hs1 : 1 ≤ Real.sqrt (x : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ x)
    have hbig : ((Nat.log 2 x + 1 : ℕ) : ℝ)^k ≤ (2 / Real.log 2)^k * Real.sqrt x := by
      exact (pow_le_pow_left₀ (by positivity) hcount k).trans (by
        rw [mul_pow]; gcongr)
    have hsm : (k : ℝ) * ((x.sqrt : ℝ)+1) ≤ (2*(k : ℝ)) * Real.sqrt x := by
      calc
        _ ≤ (k : ℝ) * (2 * Real.sqrt x) := by gcongr; linarith
        _ = _ := by ring
    push_cast
    calc
      _ ≤ ((2 / Real.log 2)^k * Real.sqrt x) * ((2*(k : ℝ)) * Real.sqrt x) :=
        mul_le_mul (by exact_mod_cast hbig) hsm (by positivity) (by positivity)
      _ = C₁ * x := by
        dsimp [C₁]
        calc
          _ = (2 / Real.log 2)^k * (2*(k : ℝ)) * (Real.sqrt x)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hx0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx0
  · have hxb : x ≤ B := by omega
    have h : (Nat.log 2 x + 1)^k * (k*(x.sqrt+1)) ≤
        (Nat.log 2 B + 1)^k * (k*(B.sqrt+1)) := by
      gcongr
    have h1x : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    calc
      _ ≤ C₀ := by dsimp [C₀]; exact_mod_cast h
      _ ≤ C₀*x := by simpa using mul_le_mul_of_nonneg_left h1x hc0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx0

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- All small shifted primes together contribute only a linear error. -/
theorem sum_small_shift_sqrt_exceptions_le_linear (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ,
      (∑ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
        ((((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)).filter (fun n ↦
          (∀ i, (t i).val ∈ eligibleExponents n) ∧
          ∃ i, n - 2^((t i).val) ≤ x.sqrt)).card : ℝ)) ≤ C*x := by
  obtain ⟨C,hC⟩ := logarithmic_sqrt_error_le_linear k
  refine ⟨C, fun x ↦ ?_⟩
  by_cases hx : 0 < x
  · have h := sum_small_shift_exceptions_le ((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)) x k x.sqrt
    exact le_trans (by exact_mod_cast h) (hC x hx)
  · have hx' : x = 0 := by omega
    subst x
    simp

end Erdos1950



set_option maxHeartbeats 1800000

namespace Erdos1950

open scoped BigOperators

/-- After removing small shifted primes, only the linear bound for the sifted
large-prime tuples is needed for the entire odd-moment problem. -/
theorem odd_moment_of_large_shift_tuple_bound (k : ℕ)
    (hlarge : ∃ C : ℝ, ∀ x : ℕ,
      (∑ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
        ((((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)).filter (fun n ↦
          (∀ i, (t i).val ∈ eligibleExponents n) ∧
          ∀ i, x.sqrt < n - 2^((t i).val))).card : ℝ)) ≤ C*x) :
    ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C*x := by
  let s (x : ℕ) := (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0)
  obtain ⟨C,hC⟩ := hlarge
  obtain ⟨A,hA⟩ := sum_small_shift_sqrt_exceptions_le_linear k
  refine linear_moment_of_descFactorial s ?_ repCount k ?_
  · intro x
    simpa [s] using Finset.card_filter_le (s := Finset.Icc 1 x) (fun n => n%2 ≠ 0)
  · refine ⟨A+C, fun x ↦ ?_⟩
    have hrs := sum_descFactorial_eq_sum_exponent_tuple_counts (s x) x k
      (fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
    classical
    let T := Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))
    have hsplit (t : T) :
        ((s x).filter (fun n ↦ ∀ i, (t i).val ∈ eligibleExponents n)).card =
          ((s x).filter (fun n ↦ (∀ i, (t i).val ∈ eligibleExponents n) ∧
            ∃ i, n - 2^((t i).val) ≤ x.sqrt)).card +
          ((s x).filter (fun n ↦ (∀ i, (t i).val ∈ eligibleExponents n) ∧
            ∀ i, x.sqrt < n - 2^((t i).val))).card := by
      let ok (n : ℕ) := ∀ i, (t i).val ∈ eligibleExponents n
      let sm (n : ℕ) := ∃ i, n - 2^((t i).val) ≤ x.sqrt
      have hgood : (s x).filter (fun n ↦ ok n ∧ ¬ sm n) =
          (s x).filter (fun n ↦ ok n ∧ ∀ i, x.sqrt < n - 2^((t i).val)) := by
        ext n
        simp only [Finset.mem_filter, sm, not_exists, not_le]
      have h1 : (((s x).filter ok).filter sm) = (s x).filter (fun n ↦ ok n ∧ sm n) := by
        ext n
        simp only [Finset.mem_filter]
        tauto
      have h2 : (((s x).filter ok).filter fun n ↦ ¬ sm n) =
          (s x).filter (fun n ↦ ok n ∧ ¬ sm n) := by
        ext n
        simp only [Finset.mem_filter]
        tauto
      have hpart := Finset.card_filter_add_card_filter_not (s := (s x).filter ok) sm
      rw [h1,h2,hgood] at hpart
      exact hpart.symm
    rw [← Nat.cast_sum, hrs, Nat.cast_sum]
    simp_rw [hsplit, Nat.cast_add]
    rw [Finset.sum_add_distrib, add_mul]
    exact add_le_add (hA x) (hC x)

end Erdos1950



namespace Erdos1950

open scoped BigOperators
open Filter

/-- Each shift results in at most one candidate integer per prime up to x. -/
theorem card_prime_shift_le_primeCounting (s : Finset ℕ) (x j : ℕ)
    (hs : ∀ n ∈ s, n ≤ x) :
    ((s.filter (fun n ↦ j ∈ eligibleExponents n)).card) ≤ x.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun n : ℕ ↦ n - 2^j)
  · intro n hn
    obtain ⟨hns, hnj⟩ := Finset.mem_filter.mp hn
    exact Nat.mem_primesLE.mpr ⟨(Nat.sub_le n _).trans (hs n hns),
      (Finset.mem_filter.mp hnj).2.2⟩
  · intro n hn m hm he
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).2).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2).2.1
    change n - 2^j = m - 2^j at he
    omega

/-- Exact first-moment counting followed by the uniform upper bound
(number of exponents) times (number of primes). -/
theorem sum_repCount_le_log_mul_primeCounting (s : Finset ℕ) (x : ℕ)
    (hs : ∀ n ∈ s, n ≤ x) :
    (∑ n ∈ s, repCount n) ≤ (Nat.log 2 x + 1) * x.primeCounting := by
  rw [show (∑ n ∈ s, repCount n) = ∑ n ∈ s, (repCount n).descFactorial 1 by
    simp,
    sum_descFactorial_eq_sum_exponent_tuple_counts s x 1 hs]
  calc
    _ ≤ ∑ _ : Fin 1 ↪ ↥(Finset.range (Nat.log 2 x + 1)), x.primeCounting := by
      apply Finset.sum_le_sum
      intro t _
      convert card_prime_shift_le_primeCounting s x (t (0 : Fin 1)).val hs using 2
      congr 1
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hn, h⟩
        exact ⟨hn, h 0⟩
      · rintro ⟨hn, h⟩
        refine ⟨hn, fun j ↦ ?_⟩
        have hj : j = 0 := Subsingleton.elim _ _
        simpa [hj] using h
    _ = _ := by simp

end Erdos1950


namespace Erdos1950

open scoped BigOperators
open Filter

theorem logRange_mul_primeCounting_le_linear :
    ∃ C : ℝ, ∀ x : ℕ,
      ((Nat.log 2 x + 1 : ℕ) : ℝ) * (x.primeCounting : ℝ) ≤ C * x := by
  obtain ⟨r, hr⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  let B : ℕ := max 2 ⌈r⌉₊
  let C₁ := (2 / Real.log 2) * (Real.log 4 + 1)
  let C₀ := ((Nat.log 2 B + 1 : ℕ) : ℝ) * (B.primeCounting : ℝ)
  have hc0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc1 : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  refine ⟨C₀ + C₁, fun x ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by positivity
  by_cases hx : B ≤ x
  · have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxr : r ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (le_max_right 2 ⌈r⌉₊) hx)
    have hp := hr (x : ℝ) hxr
    rw [Nat.floor_natCast] at hp
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have h2x : Real.log 2 ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
    have hpw : 2^(Nat.log 2 x) ≤ x :=
      Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have hlog := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^(Nat.log 2 x) by positivity)
      (by exact_mod_cast hpw : (2 : ℝ)^(Nat.log 2 x) ≤ x)
    rw [Real.log_pow] at hlog
    have hcount : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) / Real.log 2 := by
      apply (le_div_iff₀ hl2).2
      push_cast
      nlinarith
    calc
      _ ≤ (2 * Real.log (x : ℝ) / Real.log 2) * ((Real.log 4 + 1) * x / Real.log (x : ℝ)) :=
        mul_le_mul hcount hp (by positivity) (by positivity)
      _ = C₁ * x := by
        dsimp [C₁]
        field_simp [hl2.ne',hlx.ne']
      _ ≤ (C₀ + C₁) * x := by gcongr; linarith
  · have hxb : x ≤ B := by omega
    by_cases hz : x = 0
    · simp [hz]
    · have hlog : Nat.log 2 x + 1 ≤ Nat.log 2 B + 1 := Nat.succ_le_succ (Nat.log_mono_right hxb)
      have hpr : x.primeCounting ≤ B.primeCounting := Nat.monotone_primeCounting hxb
      have h1x : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
      calc
        _ ≤ C₀ := mul_le_mul (by exact_mod_cast hlog) (by exact_mod_cast hpr)
          (by positivity) (by positivity)
        _ ≤ C₀ * x := by simpa using mul_le_mul_of_nonneg_left h1x hc0
        _ ≤ (C₀ + C₁) * x := by gcongr; linarith

theorem firstMoment_linear :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, (repCount n : ℝ)^1) ≤ C*x := by
  obtain ⟨C,hC⟩ := logRange_mul_primeCounting_le_linear
  refine ⟨C, fun x ↦ ?_⟩
  have h := sum_repCount_le_log_mul_primeCounting (Finset.Icc 1 x) x
    (fun n hn ↦ (Finset.mem_Icc.mp hn).2)
  have h' : (∑ n ∈ Finset.Icc 1 x, (repCount n : ℝ)) ≤
      ((Nat.log 2 x + 1 : ℕ) : ℝ) * (x.primeCounting : ℝ) := by exact_mod_cast h
  simpa only [pow_one] using h'.trans (hC x)

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem oddMoment_of_high_moments (k : ℕ)
    (h : 2 ≤ k → ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C*x) :
    ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C*x := by
  by_cases hk : 2 ≤ k
  · exact h hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · refine ⟨1, fun x ↦ ?_⟩
    have hc : ((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)).card ≤ x := by
      simpa using Finset.card_filter_le (s := Finset.Icc 1 x) (fun n => n%2 ≠ 0)
    simpa using (by exact_mod_cast hc :
      ((((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)).card : ℕ) : ℝ) ≤ x)
  · obtain ⟨C,hC⟩ := firstMoment_linear
    refine ⟨C, fun x ↦ le_trans ?_ (hC x)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z hz hmem ↦ by positivity)

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- Divisors of the Mersenne number are detected by the multiplicative order
of two, the summation switch in the proof of equation (15). -/
theorem dvd_mersenne_iff_order_dvd (d m : ℕ) :
    d ∣ 2^m - 1 ↔ orderOf (2 : ZMod d) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have hpow : 1 ≤ (2 : ℕ)^m := Nat.one_le_pow m _ (by decide)
  rw [← Nat.modEq_iff_dvd' hpow, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

/-- The pullback of a divisor indicator through the Mersenne sequence
is the indicator of multiples of the corresponding cyclic order. -/
theorem sum_dvd_mersenne_eq_sum_order_multiples (s : Finset ℕ) (u : Finset ℕ)
    (w : ℕ → ℝ) :
    (∑ m ∈ s, ∑ d ∈ u, if d ∣ 2^m-1 then w d else 0) =
      ∑ d ∈ u, ∑ m ∈ s, if orderOf (2 : ZMod d) ∣ m then w d else 0 := by
  simp_rw [dvd_mersenne_iff_order_dvd]
  rw [Finset.sum_comm]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Finite double counting gives exactly the weighted floor on the order side. -/
theorem sum_dvd_mersenne_eq_div_order (L : ℕ) (u : Finset ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ Finset.range L, ∑ d ∈ u, if d ∣ 2^(m+1)-1 then w d else 0) =
      ∑ d ∈ u, (L / orderOf (2 : ZMod d) : ℕ) * w d := by
  simp_rw [dvd_mersenne_iff_order_dvd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- A bound for the weighted reciprocal-order sum gives the required linear
average of the associated divisibility weights. -/
theorem sum_dvd_mersenne_le_mul_order_sum (L : ℕ) (u : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ u, 0 ≤ w d) :
    (∑ m ∈ Finset.range L, ∑ d ∈ u, if d ∣ 2^(m+1)-1 then w d else 0) ≤
      (L : ℝ) * (∑ d ∈ u, w d / orderOf (2 : ZMod d)) := by
  rw [sum_dvd_mersenne_eq_div_order, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  calc
    _ ≤ ((L : ℝ) / orderOf (2 : ZMod d)) * w d :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (hw d hd)
    _ = _ := by ring

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- The Euler factor used by Erdős expands over exactly the squarefree divisors. -/
theorem product_one_add_over_primes_eq_sum_squarefree (n : ℕ) (hn : n ≠ 0) (B : ℝ) :
    (∏ p ∈ n.primeFactors, (1 + B/(p : ℝ))) =
      ∑ d ∈ n.divisors.filter Squarefree, B^(d.primeFactors.card)/(d : ℝ) := by
  classical
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_bij (fun d _ ↦ d.primeFactors)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn)
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2, hab]
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ (Nat.mem_primeFactors.mp (hsub hp)).1
    let d := ∏ p ∈ s, p
    have hd : d ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    have hsq : Squarefree d := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p gp ↦ (hp p gp).squarefree)
      intro a ha b hb hab
      simp only [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,hsq⟩, Nat.primeFactors_prod hp⟩
  · intro d hd
    rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Finite version of the argument: the uniform Euler-factor average follows
from the weighted reciprocal-order bound over the union of squarefree divisors. -/
theorem sum_mersenne_prime_product_le_order_bound (L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    let U := (Finset.range L).biUnion (fun m ↦ ((2^(m+1)-1 : ℕ).divisors.filter Squarefree))
    (∑ m ∈ Finset.range L, ∏ p ∈ (2^(m+1)-1 : ℕ).primeFactors,
        (1+B/(p : ℝ))) ≤
      (L : ℝ) * (∑ d ∈ U, (B^d.primeFactors.card/(d : ℝ)) / orderOf (2 : ZMod d)) := by
  classical
  intro U
  let w (d : ℕ) : ℝ := B^d.primeFactors.card/(d : ℝ)
  have heq : ∀ m ∈ Finset.range L,
      (∏ p ∈ (2^(m+1)-1 : ℕ).primeFactors, (1+B/(p : ℝ))) =
      ∑ d ∈ U, if d ∣ (2^(m+1)-1 : ℕ) then w d else 0 := by
    intro m hm
    let N := (2^(m+1)-1 : ℕ)
    have hN : N ≠ 0 := by
      have hh : (2 : ℕ)^(m+1) ≥ 2 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m+1 by omega)
      dsimp [N]
      omega
    change (∏ p ∈ N.primeFactors, (1+B/(p : ℝ))) =
      ∑ d ∈ U, if d ∣ N then w d else 0
    rw [product_one_add_over_primes_eq_sum_squarefree N hN B, ← Finset.sum_filter]
    change (∑ d ∈ N.divisors.filter Squarefree, w d) = ∑ d ∈ U.filter (fun d ↦ d ∣ N), w d
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd,hsq⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨m, hm,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.1,hN⟩,hsq⟩⟩,hd.1⟩
    · rintro ⟨hu,hd⟩
      obtain ⟨_,_,hh⟩ := Finset.mem_biUnion.mp hu
      exact ⟨⟨hd,hN⟩,(Finset.mem_filter.mp hh).2⟩
  rw [Finset.sum_congr rfl heq]
  exact sum_dvd_mersenne_le_mul_order_sum L U w (fun d _ ↦ by
    dsimp [w]; positivity)

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- All Euler-factor averages in (15) follow from summability of the
reciprocal multiplicative order over squarefree divisors, here stated with
the nonnegative weight extended to all natural indices. -/
theorem sum_mersenne_prime_product_le_linear_of_orderSeries {B : ℝ} (hB : 0 ≤ B)
    (hs : Summable (fun d : ℕ ↦ (B^d.primeFactors.card/(d : ℝ)) / orderOf (2 : ZMod d))) :
    ∃ C : ℝ, ∀ L : ℕ,
      (∑ m ∈ Finset.range L, ∏ p ∈ (2^(m+1)-1 : ℕ).primeFactors,
        (1+B/(p : ℝ))) ≤ (L : ℝ) * C := by
  refine ⟨∑' d : ℕ, (B^d.primeFactors.card/(d : ℝ)) / orderOf (2 : ZMod d),
    fun L ↦ (sum_mersenne_prime_product_le_order_bound L hB).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hs.sum_le_tsum _ (fun d _ ↦ by positivity)

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Arithmetic weight recursion used to estimate the large-order part of
the reciprocal-order series. -/
theorem primeFactorCard_weight_recursion (n : ℕ) (hn : n ≠ 0) (B : ℝ) :
    (1+B)^n.primeFactors.card =
      ∑ d ∈ n.divisors.filter Squarefree, B^d.primeFactors.card := by
  classical
  rw [← Finset.prod_const, Finset.prod_one_add]
  symm
  apply Finset.sum_bij (fun d _ ↦ d.primeFactors)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn)
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2, hab]
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ (Nat.mem_primeFactors.mp (hsub hp)).1
    let d := ∏ p ∈ s, p
    have hd : d ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    have hsq : Squarefree d := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p gp ↦ (hp p gp).squarefree)
      intro a ha b hb hab
      simp only [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,hsq⟩, Nat.primeFactors_prod hp⟩
  · intro d _
    rw [Finset.prod_const]

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- Only quadratically many distinct primes appear among the first L Mersenne numbers. -/
theorem mersenne_primeFactors_card_le (m : ℕ) :
    (2^m-1 : ℕ).primeFactors.card ≤ m := by
  let n : ℕ := 2^m-1
  change n.primeFactors.card ≤ m
  have hpow : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.two_le
  by_cases hn : n = 0
  · simp [hn]
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hc : 2^n.primeFactors.card ≤ (2 : ℕ)^m := hpow.trans (hprod.trans (Nat.sub_le _ _))
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hc

/-- All prime factors of a divisor whose positive order is at most L
occur in this finite set. -/
def smallOrderPrimes (L : ℕ) : Finset ℕ :=
  (Finset.range L).biUnion fun i ↦ (2^(i+1)-1 : ℕ).primeFactors

theorem smallOrderPrimes_card_le (L : ℕ) : (smallOrderPrimes L).card ≤ L * L := by
  unfold smallOrderPrimes
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range L, L := Finset.sum_le_sum (fun i hi ↦
      (mersenne_primeFactors_card_le (i+1)).trans (by have := Finset.mem_range.mp hi; omega))
    _ = L * L := by simp

theorem primeFactors_subset_smallOrderPrimes (d L : ℕ)
    (h : 0 < orderOf (2 : ZMod d)) (hL : orderOf (2 : ZMod d) ≤ L) :
    d.primeFactors ⊆ smallOrderPrimes L := by
  let m := orderOf (2 : ZMod d)
  have hdiv : d ∣ 2^m-1 := (dvd_mersenne_iff_order_dvd d m).2 (dvd_refl _)
  have hN : (2^m-1 : ℕ) ≠ 0 := by
    have hh : (2 : ℕ)^m ≥ 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m from h)
    omega
  intro p hp
  apply Finset.mem_biUnion.mpr
  use m-1
  constructor
  · exact Finset.mem_range.mpr (by change 0 < m at h; change m ≤ L at hL; omega)
  · have hm : m-1+1 = m := Nat.sub_add_cancel h
    rw [hm]
    exact Nat.primeFactors_mono hdiv hN hp

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Finite squarefree weights are bounded by the Euler product of any
supporting finite set of primes. -/
theorem sum_squarefree_weights_le_support_product (u P : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ d ∈ u, Squarefree d) (hP : ∀ d ∈ u, d.primeFactors ⊆ P) :
    (∑ d ∈ u, B^d.primeFactors.card/(d : ℝ)) ≤ ∏ p ∈ P, (1+B/(p : ℝ)) := by
  classical
  rw [Finset.prod_one_add]
  let w (s : Finset ℕ) : ℝ := ∏ p ∈ s, B/(p : ℝ)
  change _ ≤ ∑ s ∈ P.powerset, w s
  have hi : Set.InjOn Nat.primeFactors (↑u : Set ℕ) := by
    intro a ha b hb eq
    rw [← Nat.prod_primeFactors_of_squarefree (hs a ha),
        ← Nat.prod_primeFactors_of_squarefree (hs b hb), eq]
  have hsub : u.image Nat.primeFactors ⊆ P.powerset := by
    intro s hh
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_powerset.mpr (hP d hd)
  calc
    _ = ∑ d ∈ u, w d.primeFactors := by
      apply Finset.sum_congr rfl
      intro d hd
      dsimp [w]
      rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (hs d hd)]
    _ = ∑ s ∈ u.image Nat.primeFactors, w s := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ ↦ Finset.prod_nonneg (fun p _ ↦ div_nonneg hB (by positivity)))

theorem support_product_le_exp_reciprocal_sum (P : Finset ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (∏ p ∈ P, (1+B/(p : ℝ))) ≤ Real.exp (B * ∑ p ∈ P, 1/(p : ℝ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    rw [← div_eq_mul_one_div B (p : ℝ), add_comm]
    exact Real.add_one_le_exp _

/-- Only the primes up to L² need a prime-reciprocal estimate; the
larger primes contribute at most one by the cardinality bound. -/
theorem smallOrderPrimes_reciprocal_sum (L : ℕ) :
    (∑ p ∈ smallOrderPrimes L, 1/(p : ℝ)) ≤
      (∑ p ∈ (Finset.range (L*L+1)).filter Nat.Prime, 1/(p : ℝ)) + 1 := by
  classical
  let P := smallOrderPrimes L
  let q (p : ℕ) := 1/(p : ℝ)
  change (∑ p ∈ P, q p) ≤ (∑ p ∈ (Finset.range (L*L+1)).filter Nat.Prime, q p) + 1
  rw [← Finset.sum_filter_add_sum_filter_not P (· ≤ L*L) q]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intro p hp hnot; dsimp [q]; positivity)
    intro p hp
    obtain ⟨hp,hle⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    obtain ⟨_,_,hmem⟩ := Finset.mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hmem).1
  · have hpos : (0 : ℝ) < ((L*L+1 : ℕ) : ℝ) := by positivity
    calc
      _ ≤ ∑ _ ∈ P.filter (fun p ↦ ¬ p ≤ L*L), (1 : ℝ)/((L*L+1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast (show L*L+1 ≤ p from by have := (Finset.mem_filter.mp hp).2; omega)
      _ = ((P.filter (fun p ↦ ¬ p ≤ L*L)).card : ℝ) / ((L*L+1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_iff₀ hpos).mpr (by
        rw [one_mul]
        exact_mod_cast ((Finset.card_filter_le _ _).trans ((smallOrderPrimes_card_le L).trans (Nat.le_succ _))))

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- A Chebyshev bound at powers of two controls each prime reciprocal block. -/
theorem prime_reciprocal_dyadic_block {C : ℝ} (j : ℕ)
    (hC : ((j+1 : ℕ) : ℝ) * ((2^(j+1) : ℕ).primeCounting : ℝ) ≤ C * 2^(j+1)) :
    (∑ p ∈ (Nat.primesLE (2^(j+1))).filter (fun p ↦ 2^j < p), 1/(p : ℝ)) ≤
      2*C / ((j+1 : ℕ) : ℝ) := by
  let S := (Nat.primesLE (2^(j+1))).filter (fun p ↦ 2^j < p)
  have hc : (S.card : ℝ) ≤ ((2^(j+1) : ℕ).primeCounting : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Nat.primesLE_card_eq_primeCounting _))
  have hj : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  have hp : (0 : ℝ) < 2^j := by positivity
  change (∑ p ∈ S, _) ≤ _
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) / 2^j := by
      apply Finset.sum_le_sum
      intro p hp'
      apply one_div_le_one_div_of_le hp
      exact_mod_cast (Finset.mem_filter.mp hp').2.le
    _ = (S.card : ℝ) / 2^j := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hp hj).mpr
      calc
        _ ≤ ((2^(j+1) : ℕ).primeCounting : ℝ) * ((j+1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hc hj.le
        _ ≤ C * 2^(j+1) := by simpa only [mul_comm] using hC
        _ = _ := by rw [pow_succ]; ring

/-- If the per-block bound is available, Icc summation gives the logarithmic
harmonic bound on the prime reciprocal sum at powers of two. -/
theorem prime_reciprocal_le_harmonic_of_blocks {C : ℝ}
    (h : ∀ j : ℕ, (∑ p ∈ (Nat.primesLE (2^(j+1))).filter (fun p ↦ 2^j < p),
      1/(p : ℝ)) ≤ C/((j+1 : ℕ) : ℝ)) :
    ∀ n : ℕ, (∑ p ∈ Nat.primesLE (2^n), 1/(p : ℝ)) ≤ C * (harmonic n : ℝ) := by
  intro n
  induction n with
  | zero => norm_num [Nat.primesLE]
  | succ n ih =>
    have hsplit : (Nat.primesLE (2^(n+1))).filter (fun p ↦ ¬2^n < p) =
        Nat.primesLE (2^n) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
      constructor
      · rintro ⟨⟨_, hp⟩, hle⟩
        exact ⟨hle, hp⟩
      · rintro ⟨hle,hp⟩
        exact ⟨⟨hle.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)),hp⟩,hle⟩
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ 2^n < p), hsplit,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
    simpa [add_comm, div_eq_mul_inv] using add_le_add (h n) ih

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Prime reciprocals up to a power of two have a uniform log-log bound. -/
theorem prime_reciprocal_dyadic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ p ∈ Nat.primesLE (2^n), 1/(p : ℝ)) ≤ C * (1 + Real.log n) := by
  obtain ⟨C,hC⟩ := logRange_mul_primeCounting_le_linear
  have hc : 0 ≤ max 0 C := le_max_left _ _
  refine ⟨2 * max 0 C, by positivity, fun n ↦ ?_⟩
  apply (prime_reciprocal_le_harmonic_of_blocks (C := 2*max 0 C) ?_ n).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity))
  intro j
  apply prime_reciprocal_dyadic_block
  have h := hC (2^(j+1))
  rw [Nat.log_pow (by decide : 1 < 2), Nat.cast_pow, Nat.cast_ofNat] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (show ((j+1 : ℕ) : ℝ) ≤ (((j+1)+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ (j+1)) (by positivity)
    _ ≤ C * 2^(j+1) := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Polynomial control on the aggregate squarefree weights in a dyadic
order range, in the logarithmic scale of the actual order. -/
theorem sum_weights_smallOrder_dyadic {B : ℝ} (hB : 0 ≤ B) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ (j : ℕ) (u : Finset ℕ),
      (∀ d ∈ u, Squarefree d) →
      (∀ d ∈ u, 0 < orderOf (2 : ZMod d) ∧ orderOf (2 : ZMod d) ≤ 2^(j+1)) →
      (∑ d ∈ u, B^d.primeFactors.card/(d : ℝ)) ≤ A * ((2*j+2 : ℕ) : ℝ)^K := by
  obtain ⟨C,hC,hpi⟩ := prime_reciprocal_dyadic
  refine ⟨Real.exp (B*(C+1)), B*C, by positivity, by positivity, fun j u hu ho ↦ ?_⟩
  let L : ℕ := 2^(j+1)
  have he : L*L = (2 : ℕ)^(2*j+2) := by
    dsimp [L]
    rw [← pow_add]
    congr 1 <;> omega
  calc
    _ ≤ ∏ p ∈ smallOrderPrimes L, (1+B/(p : ℝ)) :=
      sum_squarefree_weights_le_support_product u _ hB hu
        (fun d hd ↦ primeFactors_subset_smallOrderPrimes d L (ho d hd).1 (ho d hd).2)
    _ ≤ _ := support_product_le_exp_reciprocal_sum _ hB
    _ ≤ Real.exp (B * (C * (1 + Real.log (2*j+2 : ℕ)) + 1)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hB
      apply (smallOrderPrimes_reciprocal_sum L).trans
      rw [he]
      refine add_le_add ?_ le_rfl
      simpa only [Nat.primesLE_eq_filter_range] using hpi (2*j+2)
    _ = _ := by
      rw [show B*(C*(1+Real.log (2*j+2 : ℕ))+1) =
            B*(C+1)+Real.log (2*j+2 : ℕ)*(B*C) by ring,
          Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < ((2*j+2 : ℕ) : ℝ))]

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Uniform finite form of the weighted reciprocal-order estimate needed
for the Euler factors: partition by the dyadic range of the order. -/
theorem squarefree_weighted_order_sum_bounded {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ u : Finset ℕ,
      (∀ d ∈ u, Squarefree d) →
      (∀ d ∈ u, 0 < orderOf (2 : ZMod d)) →
      (∑ d ∈ u, (B^d.primeFactors.card/(d : ℝ)) / orderOf (2 : ZMod d)) ≤ C := by
  obtain ⟨A,K,hA,hK,hAK⟩ := sum_weights_smallOrder_dyadic hB
  let k := ⌈K⌉₊
  let M : ℕ → ℝ := fun j ↦ A * 2^k * (((j+1 : ℕ) : ℝ)^k * (1/2 : ℝ)^j)
  have hM : Summable M := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
      (r := (1/2 : ℝ)) (by norm_num)
    have hshift := (summable_nat_add_iff 1).2 h
    have he : M = fun j : ℕ ↦
        (A * 2^k * (2 : ℝ)) * (((j+1 : ℕ) : ℝ)^k * (1/2 : ℝ)^(j+1)) := by
      funext j
      dsimp [M]
      rw [pow_succ (1/2 : ℝ)]
      ring
    rw [he]
    exact hshift.mul_left (A * 2^k * (2 : ℝ))
  refine ⟨∑' j, M j, fun u hu hp ↦ ?_⟩
  let o (d : ℕ) := orderOf (2 : ZMod d)
  let f (d : ℕ) := Nat.log 2 (o d)
  let w (d : ℕ) : ℝ := B^d.primeFactors.card / (d : ℝ)
  have hw (d : ℕ) : 0 ≤ w d := by dsimp [w]; positivity
  change (∑ d ∈ u, w d / o d) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image f)
    (fun d hd ↦ Finset.mem_image_of_mem f hd)]
  apply le_trans _ (hM.sum_le_tsum (u.image f) (fun j _ ↦ by dsimp [M]; positivity))
  apply Finset.sum_le_sum
  intro j hj
  let v := u.filter (fun d ↦ f d = j)
  have hlo (d : ℕ) (hd : d ∈ v) : 2^j ≤ o d := by
    obtain ⟨hd,hj⟩ := Finset.mem_filter.mp hd
    rw [← hj]
    exact Nat.pow_log_le_self _ (hp d hd).ne'
  have hup (d : ℕ) (hd : d ∈ v) : o d < 2^(j+1) := by
    rw [← (Finset.mem_filter.mp hd).2]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  change (∑ d ∈ v, w d / o d) ≤ M j
  calc
    _ ≤ ∑ d ∈ v, w d / (2 : ℝ)^j := by
      apply Finset.sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_left (hw d) (by positivity) (by exact_mod_cast hlo d hd)
    _ = (∑ d ∈ v, w d) / (2 : ℝ)^j := (Finset.sum_div ..).symm
    _ ≤ (A * ((2*j+2 : ℕ) : ℝ)^K) / (2 : ℝ)^j := by
      gcongr
      exact hAK j v (fun d hd ↦ hu d (Finset.mem_filter.mp hd).1)
        (fun d hd ↦ ⟨hp d (Finset.mem_filter.mp hd).1,(hup d hd).le⟩)
    _ ≤ (A * ((2*j+2 : ℕ) : ℝ)^k) / (2 : ℝ)^j := by
      gcongr
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2*j+2 by omega))
        (Nat.le_ceil K)
    _ = M j := by
      rw [div_eq_mul_inv, ← inv_pow]
      push_cast
      rw [show (2 : ℝ)*(j : ℝ)+2 = 2*((j : ℝ)+1) by ring, mul_pow]
      dsimp [M]
      rw [Nat.cast_add, Nat.cast_one, one_div]
      ring

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- The order bound applies to squarefree divisors of positive-index
Mersenne numbers, which automatically have positive multiplicative order. -/
theorem sum_mersenne_prime_product_le_linear {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ L : ℕ,
      (∑ m ∈ Finset.range L, ∏ p ∈ (2^(m+1)-1 : ℕ).primeFactors,
        (1+B/(p : ℝ))) ≤ (L : ℝ) * C := by
  obtain ⟨C,hC⟩ := squarefree_weighted_order_sum_bounded hB
  refine ⟨C, fun L ↦ (sum_mersenne_prime_product_le_order_bound L hB).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hC
  · intro d hd
    obtain ⟨_,_,hdm⟩ := Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hdm).2
  · intro d hd
    obtain ⟨m,_,hdm⟩ := Finset.mem_biUnion.mp hd
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdm).1
    have ho := (dvd_mersenne_iff_order_dvd d (m+1)).mp hdiv
    exact Nat.pos_of_ne_zero (fun hz ↦ by
      rw [hz, zero_dvd_iff] at ho
      omega)

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- Raising any power of a local Euler factor can be absorbed by enlarging
the numerator; the denominator remains the same prime. -/
theorem one_add_div_pow_le {B p : ℝ} (hB : 0 ≤ B) (hp : 1 ≤ p) (r : ℕ) :
    (1+B/p)^r ≤ 1+((1+B)^r-1)/p := by
  have hp0 : 0 < p := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have hC : 0 ≤ (1+B)^r-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    rw [pow_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    have hdiv : 1/p ≤ 1 := (div_le_iff₀ hp0).mpr (by simpa using hp)
    let C : ℝ := (1+B)^r-1
    have hC' : 0 ≤ C := hC
    have hCB : 0 ≤ C*B := mul_nonneg hC' hB
    have hsmall : C/p * (B/p) ≤ (C*B)/p := by
      calc
        _ = ((C*B)/p) * (1/p) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hdiv (div_nonneg hCB hp0.le)
    calc
      _ = 1 + C/p + B/p + C/p*(B/p) := by dsimp [C]; ring
      _ ≤ 1 + C/p + B/p + (C*B)/p := add_le_add_right hsmall _
      _ = _ := by dsimp [C]; ring

/-- Powers of the collision Euler product still admit the same linear
averaging method with a larger fixed weight. -/
theorem primeEuler_pow_le {B : ℝ} (hB : 0 ≤ B) (n r : ℕ) :
    (∏ p ∈ n.primeFactors, (1+B/(p : ℝ)))^r ≤
      ∏ p ∈ n.primeFactors, (1 + ((1+B)^r-1)/(p : ℝ)) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod (by intro p hp; positivity)
  intro p hp
  exact one_add_div_pow_le hB (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le) r

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem sum_mersenne_prime_product_pow_le_linear {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    ∃ C : ℝ, ∀ L : ℕ,
      (∑ m ∈ Finset.range L, (∏ p ∈ (2^(m+1)-1 : ℕ).primeFactors,
        (1+B/(p : ℝ)))^r) ≤ (L : ℝ) * C := by
  obtain ⟨C,hC⟩ := sum_mersenne_prime_product_le_linear
    (B := (1+B)^r-1) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  refine ⟨C, fun L ↦ le_trans (Finset.sum_le_sum (fun m _ ↦
    primeEuler_pow_le hB (2^(m+1)-1) r)) (hC L)⟩

end Erdos1950



namespace Erdos1950

open scoped BigOperators

/-- After fixing a positive oriented difference, deleting its high
coordinate still determines the tuple. -/
theorem oriented_gap_fiber_card_le {k L : ℕ} (a b : Fin k) (hab : a ≠ b)
    (s : Finset (Fin k → Fin L)) (g : ℕ) :
    (s.filter (fun t ↦ (t b).val + g = (t a).val)).card ≤ L^(k-1) := by
  classical
  let T := { i : Fin k // i ≠ a } → Fin L
  let f (t : Fin k → Fin L) : T := fun i ↦ t i
  have hc : Fintype.card {i : Fin k // i ≠ a} = k-1 := by
    rw [Fintype.card_subtype]
    have he : (Finset.univ.filter (fun i : Fin k ↦ i ≠ a)) = Finset.univ.erase a := by
      ext i
      simp
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← show Fintype.card T = L^(k-1) by simp [T, Fintype.card_fun, hc], ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f (by simp)
  intro x hx y hy he
  funext i
  by_cases hi : i = a
  · subst i
    have hxy := congrFun he (⟨b,Ne.symm hab⟩ : {i : Fin k // i ≠ a})
    change x b = y b at hxy
    apply Fin.ext
    have hxg := (Finset.mem_filter.mp hx).2
    have hyg := (Finset.mem_filter.mp hy).2
    rw [← hxg, ← hyg, hxy]
  · exact congrFun he ⟨i,hi⟩

/-- Summing weights over an oriented gap is bounded by the number of free
coordinates times the one-dimensional gap average. -/
theorem sum_oriented_gap_weights {k L : ℕ} (a b : Fin k) (hab : a ≠ b)
    (s : Finset (Fin k → Fin L)) (h : ∀ t ∈ s, t b < t a)
    (w : ℕ → ℝ) (hw : ∀ g, 0 ≤ w g) :
    (∑ t ∈ s, w ((t a).val - (t b).val)) ≤
      ((L : ℝ)^(k-1)) * ∑ g ∈ Finset.Icc 1 L, w g := by
  classical
  let f (t : Fin k → Fin L) := (t a).val - (t b).val
  have hm : ∀ t ∈ s, f t ∈ Finset.Icc 1 L := by
    intro t ht
    apply Finset.mem_Icc.mpr
    dsimp [f]
    have ht' : (t b).val < (t a).val := h t ht
    have ha := (t a).isLt
    omega
  change (∑ t ∈ s, w (f t)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  have he : s.filter (fun t ↦ f t = g) =
      s.filter (fun t ↦ (t b).val + g = (t a).val) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht,hg⟩
      have hh : (t b).val < (t a).val := h t ht
      change (t a).val - (t b).val = g at hg
      exact ⟨ht,by omega⟩
    · rintro ⟨ht,hg⟩
      refine ⟨ht,?_⟩
      dsimp [f]
      omega
  calc
    _ = ((s.filter (fun t ↦ f t = g)).card : ℝ) * w g := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast oriented_gap_fiber_card_le a b hab s g)
        (hw g)

end Erdos1950



namespace Erdos1950

/-- At odd primes, a collision of two powers of two depends only on the gap
between their exponents. -/
theorem prime_dvd_pow_two_difference_iff {p a b : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hab : a ≤ b) :
    p ∣ 2^b - 2^a ↔ p ∣ 2^(b-a) - 1 := by
  have hfac : 2^b - 2^a = 2^a * (2^(b-a) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hab]
  rw [hfac, hp.dvd_mul]
  have hndiv : ¬ p ∣ 2 := by
    intro hd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).1 hd).resolve_left hp.ne_one)
  have hn : ¬ p ∣ 2^a := fun hpw ↦ hndiv (hp.dvd_of_dvd_pow hpw)
  exact or_iff_right hn

theorem pow_two_modEq_iff_gap {p a b : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hab : a ≤ b) :
    (2^a : ℕ) ≡ 2^b [MOD p] ↔ p ∣ 2^(b-a) - 1 := by
  have hpow : (2 : ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) hab
  exact (Nat.modEq_iff_dvd' hpow).trans (prime_dvd_pow_two_difference_iff hp hp2 hab)

end Erdos1950


namespace Erdos1950

/-- A prime avoiding all positive exponent gaps sees a full set of distinct
residue obstructions for the tuple. This isolates the collision check in (11). -/
theorem card_power_residues_of_no_gap_collision {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (s : Finset ℕ)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, a < b → ¬ p ∣ 2^(b-a)-1) :
    (s.image (fun a ↦ 2^a % p)).card = s.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | h | hba
  · exact False.elim (hgap a ha b hb hab
      ((pow_two_modEq_iff_gap hp hp2 hab.le).mp he))
  · exact h
  · exact False.elim (hgap b hb a ha hba
      ((pow_two_modEq_iff_gap hp hp2 hba.le).mp he.symm))

theorem card_power_residues_le_prime (p : ℕ) (hp : 0 < p) (s : Finset ℕ) :
    (s.image (fun a ↦ 2^a % p)).card ≤ p := by
  calc
    _ ≤ (Finset.range p).card := by
      apply Finset.card_le_card
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
    _ = _ := Finset.card_range _

end Erdos1950


namespace Erdos1950

open scoped BigOperators

def collisionProduct (s : Finset ℕ) : ℕ :=
  ∏ ab ∈ (s ×ˢ s).filter (fun ab ↦ ab.1 < ab.2), (2^(ab.2-ab.1)-1)

/-- The bad-prime product detects exactly collisions among the chosen exponents. -/
theorem prime_dvd_collisionProduct_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (s : Finset ℕ) :
    p ∣ collisionProduct s ↔
      ∃ a ∈ s, ∃ b ∈ s, a < b ∧ ((2^a : ℕ) ≡ 2^b [MOD p]) := by
  rw [collisionProduct, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨⟨a,b⟩,hab,hf⟩
    obtain ⟨hin, hlt⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hin
    exact ⟨a,ha,b,hb,hlt,(pow_two_modEq_iff_gap hp hp2 hlt.le).mpr hf⟩
  · rintro ⟨a,ha,b,hb,hab,h⟩
    exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩,
      (pow_two_modEq_iff_gap hp hp2 hab.le).mp h⟩

end Erdos1950



namespace Erdos1950

open scoped BigOperators

lemma prod_biUnion_le_nested {α β : Type*} [DecidableEq β] (s : Finset α)
    (P : α → Finset β) (w : β → ℝ) (hw : ∀ b, 1 ≤ w b) :
    (∏ b ∈ s.biUnion P, w b) ≤ ∏ a ∈ s, ∏ b ∈ P a, w b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have h₀ : 0 ≤ ∏ b ∈ P a, w b :=
      Finset.prod_nonneg (fun b _ ↦ (zero_le_one.trans (hw b)))
    apply le_trans _ (mul_le_mul_of_nonneg_left ih h₀)
    rw [← Finset.prod_union_inter]
    apply le_mul_of_one_le_right
      (Finset.prod_nonneg (fun b _ ↦ zero_le_one.trans (hw b)))
    have hh : (∏ _b ∈ (P a ∩ s.biUnion P), (1 : ℝ)) ≤ ∏ b ∈ (P a ∩ s.biUnion P), w b :=
      Finset.prod_le_prod (by simp) (fun b _ ↦ hw b)
    simpa using hh

lemma prod_le_sum_card_powers_add_one {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    (∏ a ∈ s, w a) ≤ 1 + ∑ a ∈ s, (w a)^s.card := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s w hs
    have h : (∏ b ∈ s, w b) ≤ (w a)^s.card := by
      simpa only [Finset.prod_const] using Finset.prod_le_prod hw hm
    have hp : (w a)^s.card ≤ ∑ b ∈ s, (w b)^s.card :=
      Finset.single_le_sum (fun b hb ↦ pow_nonneg (hw b hb) _) ha
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

noncomputable def gapEuler (B : ℝ) (g : ℕ) : ℝ :=
  ∏ p ∈ (2^g-1 : ℕ).primeFactors, (1+B/(p : ℝ))

lemma gapEuler_nonneg {B : ℝ} (hB : 0 ≤ B) (g : ℕ) : 0 ≤ gapEuler B g := by
  unfold gapEuler
  apply Finset.prod_nonneg
  intro p hp
  positivity

@[simp] lemma gapEuler_zero (B : ℝ) : gapEuler B 0 = 1 := by simp [gapEuler]

lemma sum_gapEuler_Icc_le_linear {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
      (∑ g ∈ Finset.Icc 1 L, (gapEuler B g)^r) ≤ (L : ℝ)*C := by
  obtain ⟨C,hC⟩ := sum_mersenne_prime_product_pow_le_linear hB r
  refine ⟨max 0 C,le_max_left _ _,fun L ↦ ?_⟩
  have he : (∑ g ∈ Finset.Icc 1 L, (gapEuler B g)^r) =
      ∑ m ∈ Finset.range L, (gapEuler B (m+1))^r := by
    refine Finset.sum_bij (fun g _ ↦ g-1) ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hg
      exact Finset.mem_range.mpr (by omega)
    · intro g hg z hz he
      simp only [Finset.mem_Icc] at hg hz
      omega
    · intro m hm
      exact ⟨m+1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by omega⟩
    · intro g hg
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hg).1]
  rw [he]
  exact (hC L).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end Erdos1950


namespace Erdos1950

open scoped BigOperators

lemma sum_tuple_gapEuler_le {B : ℝ} (hB : 0 ≤ B) (k r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (s : Finset (Fin k → Fin L)) (a b : Fin k),
      (∑ t ∈ s, (gapEuler B ((t a).val-(t b).val))^r) ≤ (L : ℝ)^k*C := by
  obtain ⟨C,hC,h⟩ := sum_gapEuler_Icc_le_linear hB r
  refine ⟨C+1,by positivity,fun L s a b ↦ ?_⟩
  classical
  have hc : ∀ u : Finset (Fin k → Fin L), (u.card : ℝ) ≤ (L : ℝ)^k := by
    intro u
    exact_mod_cast (Finset.card_le_univ u).trans_eq (by simp)
  by_cases hab : a = b
  · subst b
    simp only [Nat.sub_self, gapEuler_zero, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (hc s).trans (by nlinarith [mul_nonneg (show 0 ≤ (L : ℝ)^k by positivity) hC])
  rw [← Finset.sum_filter_add_sum_filter_not s (fun t ↦ t b < t a)]
  have he : (∑ t ∈ s.filter (fun t ↦ ¬t b < t a),
      gapEuler B ((t a).val-(t b).val)^r) = ((s.filter (fun t ↦ ¬t b < t a)).card : ℝ) := by
    rw [← mul_one ((s.filter (fun t ↦ ¬t b < t a)).card : ℝ),
      ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro t ht
    have hh : (t a).val ≤ (t b).val := not_lt.mp (Finset.mem_filter.mp ht).2
    rw [Nat.sub_eq_zero_of_le hh, gapEuler_zero, one_pow]
  rw [he, mul_add, mul_one]
  apply add_le_add _ (hc _)
  have hk : k-1+1 = k := Nat.sub_add_cancel (by have := a.isLt; omega)
  calc
    _ ≤ (L : ℝ)^(k-1) * (∑ g ∈ Finset.Icc 1 L, (gapEuler B g)^r) :=
      sum_oriented_gap_weights a b hab _ (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        (fun g ↦ (gapEuler B g)^r) (fun g ↦ pow_nonneg (gapEuler_nonneg hB g) _)
    _ ≤ (L : ℝ)^(k-1) * ((L : ℝ)*C) := mul_le_mul_of_nonneg_left (h L) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ, hk]

lemma collision_product_euler_le_tuple_factors {B : ℝ} (hB : 0 ≤ B)
    {k L : ℕ} (t : Fin k → Fin L) :
    (∏ p ∈ (collisionProduct (Finset.univ.image (fun i ↦ (t i).val))).primeFactors,
      (1+B/(p : ℝ))) ≤ ∏ ab : Fin k × Fin k, gapEuler B ((t ab.1).val-(t ab.2).val) := by
  classical
  let S := Finset.univ.image (fun i ↦ (t i).val)
  let P (ab : Fin k × Fin k) := (2^((t ab.1).val-(t ab.2).val)-1 : ℕ).primeFactors
  let w (p : ℕ) : ℝ := 1+B/(p : ℝ)
  have hw (p : ℕ) : 1 ≤ w p := by dsimp [w]; linarith [div_nonneg hB (show 0 ≤ (p : ℝ) by positivity)]
  have hp : (collisionProduct S).primeFactors ⊆ (Finset.univ : Finset (Fin k × Fin k)).biUnion P := by
    intro p hp
    obtain ⟨hpp,hpd,hpn⟩ := Nat.mem_primeFactors.mp hp
    rw [collisionProduct, hpp.prime.dvd_finsetProd_iff] at hpd
    obtain ⟨⟨a,b⟩,hab,hdiv⟩ := hpd
    obtain ⟨hab,hlt⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_biUnion.mpr ⟨(j,i),Finset.mem_univ _,?_⟩
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpp,hdiv,?_⟩
    have hg : 1 ≤ (t j).val-(t i).val := by omega
    have hpow : 2 ≤ (2 : ℕ)^((t j).val-(t i).val) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hg
    dsimp [P]
    omega
  change (∏ p ∈ (collisionProduct S).primeFactors, w p) ≤ _
  apply (Finset.prod_le_prod_of_subset_of_one_le hp
    (fun p _ ↦ zero_le_one.trans (hw p)) (fun p _ _ ↦ hw p)).trans
  exact prod_biUnion_le_nested Finset.univ P w hw

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- The arithmetic collision factor in the upper-bound sieve has
bounded mean across all choices of the exponent tuple. -/
theorem sum_collision_product_euler_bounded {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (s : Finset (Fin k → Fin L)),
      (∑ t ∈ s, ∏ p ∈ (collisionProduct (Finset.univ.image (fun i ↦ (t i).val))).primeFactors,
        (1+B/(p : ℝ))) ≤ (L : ℝ)^k*C := by
  classical
  let Q : Finset (Fin k × Fin k) := Finset.univ
  let r := Q.card
  obtain ⟨C,hC,h⟩ := sum_tuple_gapEuler_le hB k r
  refine ⟨1+(r : ℝ)*C,by positivity,fun L s ↦ ?_⟩
  let c (t : Fin k → Fin L) (ab : Fin k × Fin k) :=
    gapEuler B ((t ab.1).val-(t ab.2).val)
  have hc : (s.card : ℝ) ≤ (L : ℝ)^k :=
    by exact_mod_cast (Finset.card_le_univ s).trans_eq (by simp)
  calc
    _ ≤ ∑ t ∈ s, ∏ ab ∈ Q, c t ab :=
      Finset.sum_le_sum (fun t _ ↦ collision_product_euler_le_tuple_factors hB t)
    _ ≤ ∑ t ∈ s, (1 + ∑ ab ∈ Q, (c t ab)^r) :=
      Finset.sum_le_sum (fun t _ ↦ prod_le_sum_card_powers_add_one Q (c t)
        (fun ab _ ↦ gapEuler_nonneg hB _))
    _ = (s.card : ℝ) + ∑ ab ∈ Q, ∑ t ∈ s, (c t ab)^r := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
    _ ≤ (L : ℝ)^k + ∑ _ ∈ Q, ((L : ℝ)^k * C) :=
      add_le_add hc (Finset.sum_le_sum (fun ab _ ↦ h L s ab.1 ab.2))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [r]; ring

end Erdos1950


namespace Erdos1950

theorem repCount_le_two_of_even {n : ℕ} (he : Even n) : repCount n ≤ 2 := by
  let s : Set (ℕ × ℕ) := {kp | kp.2.Prime ∧ 2 ^ kp.1 + kp.2 = n}
  let f : ℕ × ℕ → Bool := fun kp ↦ decide (kp.1 = 0)
  have hp2 (k p : ℕ) (hk : k ≠ 0) (hp : p.Prime) (hs : 2^k + p = n) : p = 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨u, hu⟩ := he
    have hpd : 2 ∣ p := by
      rw [pow_succ] at hs
      omega
    exact ((Nat.dvd_prime hp).1 hpd).resolve_left (by decide) |>.symm
  have hi : Set.InjOn f s := by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj hij
    change p.Prime ∧ 2^i + p = n at hi
    change q.Prime ∧ 2^j + q = n at hj
    change decide (i = 0) = decide (j = 0) at hij
    by_cases h0 : i = 0
    · have h1 : j = 0 := by simpa [h0] using hij.symm
      subst i
      subst j
      simp only [pow_zero] at hi hj
      congr
      omega
    · have h1 : j ≠ 0 := by simpa [h0] using hij.symm
      have ep := hp2 i p h0 hi.1 hi.2
      have eq := hp2 j q h1 hj.1 hj.2
      subst p
      subst q
      have ex : 2^i = 2^j := by omega
      exact Prod.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) ex) rfl
  change s.ncard ≤ 2
  have hc := Set.ncard_le_ncard_of_injOn f (t := (Set.univ : Set Bool))
    (fun _ _ ↦ Set.mem_univ _) hi Set.finite_univ
  simpa using hc

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem even_moment_bound (k x : ℕ) :
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 = 0),
      ((repCount n : ℝ) ^ k)) ≤ (2 : ℝ) ^ k * x := by
  let s := (Finset.Icc 1 x).filter (fun n => n % 2 = 0)
  change (∑ n ∈ s, ((repCount n : ℝ) ^ k)) ≤ _
  calc
    _ ≤ ∑ _ ∈ s, (2 : ℝ) ^ k := by
      exact Finset.sum_le_sum fun n hn =>
        pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast repCount_le_two_of_even (Nat.even_iff.2 (Finset.mem_filter.mp hn).2)) _
    _ = (s.card : ℝ) * (2 : ℝ)^k := by simp
    _ ≤ (2 : ℝ)^k * x := by
      have hsc : s.card ≤ x := by
        simpa using Finset.card_filter_le (s := Finset.Icc 1 x) (fun n => n%2=0)
      rw [mul_comm ((2 : ℝ)^k) (x : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) (by positivity)

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem theorem_2_from_odd_moments (k : ℕ)
    (hodd : ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C * x) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ)^k)) ≤ C * x := by
  obtain ⟨C, hC⟩ := hodd
  refine ⟨(2 : ℝ)^k + C, fun x ↦ ?_⟩
  have he := even_moment_bound k x
  have ho := hC x
  rw [add_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun n : ℕ => n % 2 = 0)]
  exact add_le_add he ho

end Erdos1950



namespace Erdos1950

open scoped BigOperators

noncomputable def exponentFinMap {k L : ℕ} (t : Fin k ↪ ↥(Finset.range L)) : Fin k → Fin L :=
  fun i ↦ ⟨(t i).val, Finset.mem_range.mp (t i).property⟩

theorem exponentFinMap_injective (k L : ℕ) :
    Function.Injective (exponentFinMap (k := k) (L := L)) := by
  intro t u h
  ext i
  exact congrArg Fin.val (congrFun h i)

noncomputable def tupleCollision {k L : ℕ} (t : Fin k ↪ ↥(Finset.range L)) : ℕ :=
  collisionProduct (Finset.univ.image (fun i ↦ (t i).val))

noncomputable def tupleSievedCount (k x : ℕ)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) : ℕ :=
  (((Finset.Icc 1 x).filter (fun n => n%2 ≠ 0)).filter (fun n ↦
      (∀ i, (t i).val ∈ eligibleExponents n) ∧
      ∀ i, x.sqrt < n - 2^((t i).val))).card

/-- All of the odd moment follows from the one uniform prime-tuple
sieve estimate, after averaging the checked collision factors. -/
theorem odd_moment_of_sieve_pointwise (k : ℕ)
    (hs : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (x : ℕ)
        (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (A*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ))) :
    ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C*x := by
  obtain ⟨A,B,hA,hB,hs⟩ := hs
  obtain ⟨C,hC,h⟩ := sum_collision_product_euler_bounded hB k
  apply odd_moment_of_large_shift_tuple_bound
  refine ⟨A*C,fun x ↦ ?_⟩
  classical
  let L : ℕ := Nat.log 2 x + 1
  let e (f : Fin k → Fin L) : ℝ :=
    ∏ p ∈ (collisionProduct (Finset.univ.image (fun i ↦ (f i).val))).primeFactors, (1+B/(p : ℝ))
  have hL : (0 : ℝ) < (L : ℝ)^k := by dsimp [L]; positivity
  have hex : (∑ t : Fin k ↪ ↥(Finset.range L), e (exponentFinMap t)) ≤ (L : ℝ)^k*C := by
    rw [← Finset.sum_image ((exponentFinMap_injective k L).injOn)]
    exact h L (Finset.univ.image exponentFinMap)
  change (∑ t : Fin k ↪ ↥(Finset.range L), (tupleSievedCount k x t : ℝ)) ≤ _
  calc
    _ ≤ ∑ t : Fin k ↪ ↥(Finset.range L), (A*x / (L : ℝ)^k)*e (exponentFinMap t) :=
      Finset.sum_le_sum (fun t _ ↦ hs x t)
    _ = (A*x / (L : ℝ)^k) * ∑ t : Fin k ↪ ↥(Finset.range L), e (exponentFinMap t) :=
      (Finset.mul_sum ..).symm
    _ ≤ (A*x / (L : ℝ)^k) * ((L : ℝ)^k*C) :=
      mul_le_mul_of_nonneg_left hex (div_nonneg (by positivity) hL.le)
    _ = _ := by field_simp [hL.ne']

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- Exact Erdős (1950) Theorem 2 conditional only on the pointwise
large-prime sieve estimate for k ≥ 2. -/
theorem theorem_2_from_pointwise_sieve
    (hs : ∀ k : ℕ, 2 ≤ k →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (x : ℕ)
        (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (A*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ))) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ)^k)) ≤ C*x := by
  apply theorem_2_from_odd_moments
  apply oddMoment_of_high_moments
  intro hk
  exact odd_moment_of_sieve_pointwise k (hs k hk)

end Erdos1950



namespace Erdos1950

open Finset

/-- Polynomial product of linear factors with shifts indexed by a finite set. -/
def shiftProduct {ι R : Type*} [CommRing R] (s : Finset ι) (a : ι → ℕ) (r : R) : R :=
  ∏ i ∈ s, (r - (a i : R))

theorem map_shiftProduct {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Finset ι) (a : ι → ℕ) (r : R) :
    f (shiftProduct s a r) = shiftProduct s a (f r) := by
  simp [shiftProduct, map_prod]

noncomputable def rootResidues {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) : Finset (ZMod d) :=
  Finset.univ.filter (fun r => shiftProduct s a r = 0)

/-- At coprime moduli the root counts multiply exactly. -/
theorem rootResidues_card_mul {ι : Type*} {m n : ℕ} [NeZero m] [NeZero n]
    [NeZero (m*n)] (h : m.Coprime n) (s : Finset ι) (a : ι → ℕ) :
    (rootResidues (m*n) s a).card =
      (rootResidues m s a).card * (rootResidues n s a).card := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m*n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m*n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have he (r : ZMod (m*n)) :
      shiftProduct s a r = 0 ↔
      shiftProduct s a (e r).1 = 0 ∧ shiftProduct s a (e r).2 = 0 := by
    have hf := map_shiftProduct f s a r
    have hg := map_shiftProduct g s a r
    change (e (shiftProduct s a r)).1 = shiftProduct s a (e r).1 at hf
    change (e (shiftProduct s a r)).2 = shiftProduct s a (e r).2 at hg
    rw [← hf, ← hg]
    change shiftProduct s a r = 0 ↔
      (e (shiftProduct s a r)).1 = (0 : ZMod m × ZMod n).1 ∧
      (e (shiftProduct s a r)).2 = (0 : ZMod m × ZMod n).2
    rw [← Prod.ext_iff]
    rw [← e.map_zero, e.injective.eq_iff]
  have hmap : (rootResidues (m*n) s a).map e.toEquiv.toEmbedding =
      rootResidues m s a ×ˢ rootResidues n s a := by
    ext z
    rw [mem_map, mem_product]
    simp only [rootResidues, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (he r).mp hr
    · intro hz
      refine ⟨e.symm z, (he _).mpr ?_, ?_⟩
      · simpa only [e.apply_symm_apply] using hz
      · exact e.apply_symm_apply z
  rw [← card_map e.toEquiv.toEmbedding, hmap, card_product]

/-- At a prime modulus the roots are exactly the shifted residues. -/
theorem rootResidues_prime {ι : Type*} (p : ℕ) [Fact p.Prime] [NeZero p]
    (s : Finset ι) (a : ι → ℕ) :
    rootResidues p s a = s.image (fun i => (a i : ZMod p)) := by
  classical
  ext r
  simp only [rootResidues, mem_filter, mem_univ, true_and, shiftProduct,
    prod_eq_zero_iff, sub_eq_zero, mem_image]
  constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, h.symm⟩

/-- Count with a total definition (at modulus zero, use zero). -/
noncomputable def rootCount {ι : Type*} (d : ℕ)
    (s : Finset ι) (a : ι → ℕ) : ℕ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (rootResidues d s a).card

theorem rootCount_eq_card {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) :
    rootCount d s a = (rootResidues d s a).card := by
  simp [rootCount, NeZero.ne d]

theorem rootCount_one {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    rootCount 1 s a = 1 := by
  rw [rootCount_eq_card]
  simp [rootResidues,
    show ∀ r : ZMod 1, shiftProduct s a r = 0 from fun r => Subsingleton.elim _ _]

theorem rootCount_coprime_mul {ι : Type*} {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n)
    (s : Finset ι) (a : ι → ℕ) :
    rootCount (m*n) s a = rootCount m s a * rootCount n s a := by
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  let : NeZero (m*n) := ⟨mul_ne_zero hm hn⟩
  simp only [rootCount_eq_card, rootResidues_card_mul h]

/-- The exact CRT product on squarefree moduli. -/
theorem rootCount_squarefree {ι : Type*} (d : ℕ) (hd : Squarefree d)
    (s : Finset ι) (a : ι → ℕ) :
    rootCount d s a = ∏ p ∈ d.primeFactors, rootCount p s a := by
  induction d using induction_on_primes with
  | zero => exact (hd.ne_zero rfl).elim
  | one => simp [rootCount_one]
  | prime_mul p m hp ih =>
    have hsf := squarefree_mul_iff.mp hd
    have hc : p.Coprime m := Nat.coprime_iff_isRelPrime.mpr hsf.1
    have hm : Squarefree m := hsf.2.2
    rw [rootCount_coprime_mul hp.ne_zero hm.ne_zero hc, ih hm,
      Nat.primeFactors_mul hp.ne_zero hm.ne_zero, hp.primeFactors]
    rw [Finset.singleton_union, Finset.prod_insert]
    intro hpm
    exact (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors hpm)

end Erdos1950



namespace Erdos1950

open Finset

/-- Exact residue count in a complete set of initial natural numbers, including
the incomplete final block. -/
theorem residueSet_card_range (x d : ℕ) (hd : 0 < d)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < d) :
    ((range x).filter (fun n => n % d ∈ R)).card =
      R.card * (x / d) + (R.filter (fun r => r < x % d)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun n : ℕ => n % d)
    (s := (range x).filter (fun n => n % d ∈ R))
    (t := R) (fun n hn => (mem_filter.mp hn).2)]
  have he (r : ℕ) (hr : r ∈ R) :
      (((range x).filter (fun n => n % d ∈ R)).filter
        (fun n => n % d = r)).card =
      x / d + if r < x % d then 1 else 0 := by
    have hmod : r % d = r := Nat.mod_eq_of_lt (hR r hr)
    have hsets : ((range x).filter (fun n => n % d ∈ R)).filter
        (fun n => n % d = r) = (range x).filter (fun n => n ≡ r [MOD d]) := by
      ext n
      simp only [mem_filter, Nat.ModEq, hmod]
      constructor
      · rintro ⟨⟨hn, _⟩, h⟩
        exact ⟨hn,h⟩
      · rintro ⟨hn,h⟩
        exact ⟨⟨hn,h ▸ hr⟩,h⟩
    rw [hsets, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd, hmod]
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul]
  congr 1
  rw [← sum_filter]
  simp

/-- The uniform discrepancy is at most the number of specified classes. -/
theorem residueSet_discrepancy (x d : ℕ) (hd : 0 < d)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < d) :
    |(((range x).filter (fun n => n % d ∈ R)).card : ℝ) -
      (R.card : ℝ) * x / d| ≤ (R.card : ℝ) := by
  rw [residueSet_card_range x d hd R hR, Nat.cast_add, Nat.cast_mul]
  have hcard : ((R.filter (fun r => r < x % d)).card : ℝ) ≤ R.card := by
    exact_mod_cast card_filter_le (s := R) (fun r => r < x % d)
  have hc0 : (0 : ℝ) ≤ ((R.filter (fun r => r < x % d)).card : ℝ) := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self x d
  have hhigh : (x : ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hdR).2
    have h := Nat.mod_add_div x d
    have hm := Nat.mod_lt x hd
    have hn : x ≤ (x / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d]
      omega
    exact_mod_cast hn
  have hR0 : (0 : ℝ) ≤ R.card := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlow hR0
  have h2 := mul_le_mul_of_nonneg_left hhigh hR0
  rw [mul_div_assoc]
  rw [abs_le]
  constructor <;> nlinarith

end Erdos1950



namespace Erdos1950

open Finset

/-- The nonnegative integer on which to perform the sieve. Taking the absolute
value avoids artificially introducing zero factors at points below a shift. -/
def shiftIntegerProduct {ι : Type*} (s : Finset ι) (a : ι → ℕ) (n : ℕ) : ℕ :=
  (shiftProduct s a (n : ℤ)).natAbs

theorem dvd_shiftIntegerProduct_iff {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (n d : ℕ) :
    d ∣ shiftIntegerProduct s a n ↔ shiftProduct s a (n : ZMod d) = 0 := by
  rw [shiftIntegerProduct, ← Int.natCast_dvd,
    ← CharP.intCast_eq_zero_iff (ZMod d) d]
  rw [show ((shiftProduct s a (n : ℤ) : ℤ) : ZMod d) =
      shiftProduct s a (n : ZMod d) by
    simp [shiftProduct]]

noncomputable def rootResidueValues {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) : Finset ℕ :=
  (rootResidues d s a).map ⟨ZMod.val, ZMod.val_injective d⟩

theorem rootResidueValues_card {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) :
    (rootResidueValues d s a).card = rootCount d s a := by
  simp [rootResidueValues, rootCount_eq_card]

theorem rootResidueValues_lt {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) :
    ∀ r ∈ rootResidueValues d s a, r < d := by
  intro r hr
  rcases mem_map.mp hr with ⟨z, _, rfl⟩
  exact ZMod.val_lt z

theorem dvd_shiftIntegerProduct_iff_mem {ι : Type*} (d : ℕ) [NeZero d]
    (s : Finset ι) (a : ι → ℕ) (n : ℕ) :
    d ∣ shiftIntegerProduct s a n ↔ n % d ∈ rootResidueValues d s a := by
  rw [dvd_shiftIntegerProduct_iff, rootResidueValues, ← ZMod.val_natCast d n, mem_map]
  simp only [rootResidues, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · intro hn
    exact ⟨(n : ZMod d), hn, rfl⟩
  · rintro ⟨r, hr, he⟩
    rwa [← ZMod.val_injective d he]

/-- The exact prime-shift sieve remainder bound, for all positive moduli. -/
theorem shiftIntegerProduct_discrepancy {ι : Type*} (d x : ℕ) (hd : 0 < d)
    (s : Finset ι) (a : ι → ℕ) :
    |(((range x).filter (fun n => d ∣ shiftIntegerProduct s a n)).card : ℝ)
      - (rootCount d s a : ℝ) * x / d| ≤ rootCount d s a := by
  let : NeZero d := ⟨hd.ne'⟩
  classical
  simpa only [dvd_shiftIntegerProduct_iff_mem d s a, rootResidueValues_card] using
    residueSet_discrepancy x d hd (rootResidueValues d s a) (rootResidueValues_lt d s a)

theorem large_prime_shifts_avoid_prime {ι : Type*} (s : Finset ι)
    (a : ι → ℕ) (n p : ℕ) (hp : p.Prime)
    (hprime : ∀ i ∈ s, (n - a i).Prime)
    (hlarge : ∀ i ∈ s, p < n - a i) :
    ¬ p ∣ shiftIntegerProduct s a n := by
  intro hd
  have hroot := (dvd_shiftIntegerProduct_iff s a n p).mp hd
  let : Fact p.Prime := ⟨hp⟩
  have hex : ∃ i ∈ s, (n : ZMod p) = (a i : ZMod p) := by
    simpa only [shiftProduct, prod_eq_zero_iff, sub_eq_zero] using hroot
  obtain ⟨i, hi, he⟩ := hex
  have hle : a i ≤ n := by
    have := hlarge i hi
    omega
  have hdiv : p ∣ n - a i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, he, sub_self]
  have heq := (Nat.Prime.dvd_iff_eq (hprime i hi) hp.ne_one).mp hdiv
  exact (hlarge i hi).ne' heq

end Erdos1950



namespace Erdos1950

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Divisor order reversal identifies multiples of l in divisors P with divisors of P/l. -/
theorem sum_over_divisor_multiples (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (F : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then F (P/d) else 0) =
      ∑ e ∈ (P/l).divisors, F e := by
  classical
  rw [← sum_filter]
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hP hl
  have hPl0 : P/l ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hl
    rw [h, zero_mul] at this
    exact hP this.symm
  apply sum_bij (fun d _ => P/d)
  · intro d hd
    obtain ⟨hd, hld⟩ := mem_filter.mp hd
    have hdP := dvd_of_mem_divisors hd
    refine mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hl).mpr ?_, hPl0⟩
    obtain ⟨q, hq⟩ := hld
    refine ⟨q, ?_⟩
    calc P = (P/d)*d := (Nat.div_mul_cancel hdP).symm
         _ = l * (P/d) * q := by rw [hq]; ac_rfl
  · intro d hd e he h
    have hdP := dvd_of_mem_divisors (mem_filter.mp hd).1
    have heP := dvd_of_mem_divisors (mem_filter.mp he).1
    have hd' := Nat.div_div_self hdP hP
    have he' := Nat.div_div_self heP hP
    rw [h] at hd'
    exact hd'.symm.trans he'
  · intro e he
    have hed := dvd_of_mem_divisors he
    have heP : e ∣ P := hed.trans (Nat.div_dvd_of_dvd hl)
    have hle : l ∣ P/e := by
      apply (Nat.dvd_div_iff_mul_dvd heP).mpr
      rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hl).mp hed
    exact ⟨P/e, mem_filter.mpr ⟨mem_divisors.mpr ⟨Nat.div_dvd_of_dvd heP,hP⟩,hle⟩,
      Nat.div_div_self heP hP⟩
  · intro d hd
    rfl

/-- Invert the sum over multiples in the finite divisor poset. -/
noncomputable def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ ij ∈ (P/d).divisorsAntidiagonal, (μ ij.1 : ℝ) * y (P/ij.2)

theorem upperInverse_sum (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ)
    (l : ℕ) (hl : l ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let F : ℕ → ℝ := fun e => ∑ ij ∈ e.divisorsAntidiagonal, (μ ij.1 : ℝ) * y (P/ij.2)
  change (∑ d ∈ P.divisors, if l ∣ d then F (P/d) else 0) = y l
  rw [sum_over_divisor_multiples P l hP hl F]
  have hinv : ∀ n > 0, (∑ d ∈ n.divisors, F d) = y (P/n) := by
    apply (sum_eq_iff_sum_mul_moebius_eq (f := F) (g := fun e => y (P/e))).mpr
    intro n hn
    rfl
  have hPl0 : P/l ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hl
    rw [h, zero_mul] at this
    exact hP this.symm
  rw [hinv _ (Nat.pos_of_ne_zero hPl0), Nat.div_div_self hl hP]

noncomputable def selbergG (b : BoundingSieve) (D : ℕ) : ℝ :=
  ∑ l ∈ b.prodPrimes.divisors, if l ≤ D then b.selbergTerms l else 0

theorem selbergG_pos (b : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    0 < selbergG b D := by
  unfold selbergG
  apply sum_pos'
  · intro l hl
    split_ifs
    · exact (b.selbergTerms_pos (dvd_of_mem_divisors hl)).le
    · exact le_rfl
  · refine ⟨1, one_mem_divisors.mpr b.prodPrimes_ne_zero, ?_⟩
    rw [if_pos hD]
    exact b.selbergTerms_pos (one_dvd _)

noncomputable def selbergY (b : BoundingSieve) (D : ℕ) (l : ℕ) : ℝ :=
  if l ≤ D then (μ l : ℝ) * b.selbergTerms l / selbergG b D else 0

noncomputable def selbergW (b : BoundingSieve) (D : ℕ) (d : ℕ) : ℝ :=
  upperInverse b.prodPrimes (selbergY b D) d / b.nu d

theorem selbergW_upper_sum (b : BoundingSieve) (D l : ℕ) (hl : l ∣ b.prodPrimes) :
    (∑ d ∈ b.prodPrimes.divisors, if l ∣ d then b.nu d * selbergW b D d else 0) =
      selbergY b D l := by
  rw [← upperInverse_sum b.prodPrimes b.prodPrimes_ne_zero (selbergY b D) l hl]
  -- The left hand sum is the diagonalizing transform of the weights.
  apply sum_congr rfl
  intro d hd
  have hn := b.nu_ne_zero (dvd_of_mem_divisors hd)
  simp [selbergW, hn, mul_div_cancel₀]

theorem selbergW_one (b : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    selbergW b D 1 = 1 := by
  have hG := selbergG_pos b D hD
  unfold selbergW upperInverse
  rw [Nat.div_one, b.nu_mult.map_one, div_one,
    Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℝ) * selbergY b D (b.prodPrimes / j))]
  have hsum : (∑ i ∈ b.prodPrimes.divisors, (μ i : ℝ) * selbergY b D (b.prodPrimes / (b.prodPrimes / i))) =
      selbergG b D / selbergG b D := by
    change _ = (∑ l ∈ b.prodPrimes.divisors, if l ≤ D then b.selbergTerms l else 0) / selbergG b D
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    rw [Nat.div_div_self (dvd_of_mem_divisors hi) b.prodPrimes_ne_zero]
    have hs := b.squarefree_of_mem_divisors_prodPrimes hi
    have hmu : (μ i : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    unfold selbergY
    split_ifs with h
    · calc (μ i : ℝ) * ((μ i : ℝ) * b.selbergTerms i / selbergG b D) =
          (μ i : ℝ)^2 * b.selbergTerms i / selbergG b D := by ring
        _ = _ := by rw [hmu, one_mul]
    · simp
  rw [hsum, div_self hG.ne']

/-- Exact Selberg main term for explicitly inverted truncated weights. -/
theorem selbergW_mainSum (b : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    b.mainSum (BoundingSieve.lambdaSquared (selbergW b D)) = (selbergG b D)⁻¹ := by
  have hG := selbergG_pos b D hD
  rw [b.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hsum : (∑ l ∈ b.prodPrimes.divisors, (b.selbergTerms l)⁻¹ *
      (∑ d ∈ b.prodPrimes.divisors, if l ∣ d then b.nu d * selbergW b D d else 0)^2) =
      (selbergG b D) / (selbergG b D)^2 := by
    change _ = (∑ l ∈ b.prodPrimes.divisors, if l ≤ D then b.selbergTerms l else 0) / (selbergG b D)^2
    rw [sum_div]
    apply sum_congr rfl
    intro l hl
    rw [selbergW_upper_sum b D l (dvd_of_mem_divisors hl)]
    have hg := b.selbergTerms_pos (dvd_of_mem_divisors hl)
    have hs := b.squarefree_of_mem_divisors_prodPrimes hl
    have hmu : (μ l : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    unfold selbergY
    split_ifs with h
    · rw [div_pow, mul_pow, hmu, one_mul]
      field_simp
    · simp
  rw [hsum]
  field_simp

theorem selbergY_abs_sum (b : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    (∑ l ∈ b.prodPrimes.divisors, |selbergY b D l|) = 1 := by
  have hG := selbergG_pos b D hD
  calc
    _ = selbergG b D / selbergG b D := by
      change _ = (∑ l ∈ b.prodPrimes.divisors, if l ≤ D then b.selbergTerms l else 0) / selbergG b D
      rw [sum_div]
      apply sum_congr rfl
      intro l hl
      have hmu : |(μ l : ℝ)| = 1 := by
        exact_mod_cast abs_moebius_eq_one_of_squarefree (b.squarefree_of_mem_divisors_prodPrimes hl)
      unfold selbergY
      split_ifs with h
      · rw [abs_div, abs_mul, hmu, one_mul,
          abs_of_pos (b.selbergTerms_pos (dvd_of_mem_divisors hl)), abs_of_pos hG]
      · simp
    _ = 1 := div_self hG.ne'

theorem upperInverse_abs_le (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ)
    (d : ℕ) (hd : d ∣ P) :
    |upperInverse P y d| ≤ ∑ l ∈ P.divisors, |y l| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℝ) * y (P/j))]
  calc
    _ ≤ ∑ e ∈ (P/d).divisors, |(μ ((P/d)/e) : ℝ) * y (P/e)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P/d).divisors, |y (P/e)| := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      have hmu : |(μ ((P/d)/e) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := (P/d)/e)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P/e)))
    _ = ∑ l ∈ P.divisors, if d ∣ l then |y l| else 0 := by
      rw [← sum_over_divisor_multiples P d hP hd (fun e => |y (P/e)|)]
      apply sum_congr rfl
      intro l hl
      simp only [Nat.div_div_self (dvd_of_mem_divisors hl) hP]
    _ ≤ _ := by
      apply sum_le_sum
      intro l hl
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _

theorem selbergW_abs_le_inv (b : BoundingSieve) (D d : ℕ) (hD : 1 ≤ D)
    (hd : d ∣ b.prodPrimes) :
    |selbergW b D d| ≤ (b.nu d)⁻¹ := by
  unfold selbergW
  have h := upperInverse_abs_le b.prodPrimes b.prodPrimes_ne_zero (selbergY b D) d hd
  rw [selbergY_abs_sum b D hD] at h
  rw [abs_div, abs_of_pos (b.nu_pos_of_dvd_prodPrimes hd), ← one_div]
  exact div_le_div_of_nonneg_right h (b.nu_pos_of_dvd_prodPrimes hd).le

theorem selbergW_zero_of_level_lt (b : BoundingSieve) (D d : ℕ) (hd : d ∣ b.prodPrimes)
    (hD : D < d) :
    selbergW b D d = 0 := by
  unfold selbergW upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℝ) * selbergY b D (b.prodPrimes/j))]
  have hz : (∑ e ∈ (b.prodPrimes/d).divisors,
      (μ ((b.prodPrimes/d)/e) : ℝ) * selbergY b D (b.prodPrimes/e)) = 0 := by
    apply sum_eq_zero
    intro e he
    have hediv := dvd_of_mem_divisors he
    have heP := hediv.trans (Nat.div_dvd_of_dvd hd)
    have hde : d ∣ b.prodPrimes/e := by
      apply (Nat.dvd_div_iff_mul_dvd heP).mpr
      rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp hediv
    have hq : b.prodPrimes/e ≠ 0 := by
      intro h
      have hh := Nat.div_mul_cancel heP
      rw [h, zero_mul] at hh
      exact b.prodPrimes_ne_zero hh.symm
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hde
    rw [selbergY, if_neg (not_le.mpr (hD.trans_le hle)), mul_zero]
  rw [hz, zero_div]

theorem selbergW_abs_le_level (b : BoundingSieve) (D d : ℕ) (hD : 1 ≤ D)
    (hd : d ∣ b.prodPrimes) (hnu : (b.nu d)⁻¹ ≤ (d : ℝ)) :
    |selbergW b D d| ≤ (D : ℝ) := by
  by_cases h : d ≤ D
  · exact (selbergW_abs_le_inv b D d hD hd).trans (hnu.trans (by exact_mod_cast h))
  · rw [selbergW_zero_of_level_lt b D d hd (Nat.lt_of_not_ge h), abs_zero]
    positivity

theorem lambdaSquared_zero_of_level_sq_lt (b : BoundingSieve) (D d : ℕ)
    (hd : d ∣ b.prodPrimes) (hD : D^2 < d) :
    BoundingSieve.lambdaSquared (selbergW b D) d = 0 := by
  unfold BoundingSieve.lambdaSquared
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro c hc
  split_ifs with h
  · have haP := (dvd_of_mem_divisors ha).trans hd
    have hcP := (dvd_of_mem_divisors hc).trans hd
    by_cases hA : D < a
    · rw [selbergW_zero_of_level_lt b D a haP hA, zero_mul]
    · have hC : D < c := by
        by_contra! hC
        have hprod : a*c ≤ D^2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_of_not_gt hA) hC
        have hpos : 0 < a*c := Nat.mul_pos (pos_of_mem_divisors ha) (pos_of_mem_divisors hc)
        have hlcm := Nat.le_of_dvd hpos (Nat.lcm_dvd_mul a c)
        omega
      rw [selbergW_zero_of_level_lt b D c hcP hC, mul_zero]
  · rfl

theorem lambdaSquared_abs_le (b : BoundingSieve) (D d : ℕ) (hD : 1 ≤ D)
    (hd : d ∣ b.prodPrimes)
    (hnu : ∀ a, a ∣ b.prodPrimes → (b.nu a)⁻¹ ≤ (a : ℝ)) :
    |BoundingSieve.lambdaSquared (selbergW b D) d| ≤ (d : ℝ)^2 * (D : ℝ)^2 := by
  unfold BoundingSieve.lambdaSquared
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hcard : (d.divisors.card : ℝ) ≤ d := by exact_mod_cast Nat.card_divisors_le_self d
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ c ∈ d.divisors, if d = a.lcm c then
        selbergW b D a * selbergW b D c else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ c ∈ d.divisors,
        |if d = a.lcm c then selbergW b D a * selbergW b D c else 0| := by
      exact sum_le_sum (fun a ha => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ d.divisors, ∑ c ∈ d.divisors, (D : ℝ)^2 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro c hc
      split_ifs
      · rw [abs_mul, pow_two]
        have haP := (dvd_of_mem_divisors ha).trans hd
        have hcP := (dvd_of_mem_divisors hc).trans hd
        exact mul_le_mul (selbergW_abs_le_level b D a hD haP (hnu a haP))
          (selbergW_abs_le_level b D c hD hcP (hnu c hcP)) (abs_nonneg _) hD0
      · simp
    _ = (d.divisors.card : ℝ)^2 * (D : ℝ)^2 := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

/-- A deliberately loose but uniform polynomial error bound. This suffices at
level D = floor(x^c) for small enough c. -/
theorem selbergW_errSum_le (b : BoundingSieve) (D : ℕ) (hD : 1 ≤ D)
    (hnu : ∀ a, a ∣ b.prodPrimes → (b.nu a)⁻¹ ≤ (a : ℝ))
    (hrem : ∀ d, d ∣ b.prodPrimes → |b.rem d| ≤ (d : ℝ)) :
    b.errSum (BoundingSieve.lambdaSquared (selbergW b D)) ≤ (D : ℝ)^10 := by
  unfold BoundingSieve.errSum
  let T := b.prodPrimes.divisors.filter (fun d => d ≤ D^2)
  have hfilter : (∑ d ∈ b.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared (selbergW b D) d| * |b.rem d|) =
      ∑ d ∈ T, |BoundingSieve.lambdaSquared (selbergW b D) d| * |b.rem d| := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    split_ifs with h
    · rfl
    · rw [lambdaSquared_zero_of_level_sq_lt b D d (dvd_of_mem_divisors hd) (Nat.lt_of_not_ge h),
        abs_zero, zero_mul]
  rw [hfilter]
  have hcard : T.card ≤ D^2 := by
    calc
      _ ≤ (Icc 1 (D^2)).card := by
        apply card_le_card
        intro d hd
        obtain ⟨hd, hle⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨pos_of_mem_divisors hd, hle⟩
      _ = _ := by simp
  calc
    _ ≤ ∑ d ∈ T, (D : ℝ)^8 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd, hle⟩ := mem_filter.mp hd
      have hdP := dvd_of_mem_divisors hd
      have hdR : (d : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast hle
      calc
        _ ≤ ((d : ℝ)^2 * (D : ℝ)^2) * (d : ℝ) :=
          mul_le_mul (lambdaSquared_abs_le b D d hD hdP hnu) (hrem d hdP)
            (abs_nonneg _) (by positivity)
        _ ≤ (((D : ℝ)^2)^2 * (D : ℝ)^2) * (D : ℝ)^2 := by gcongr
        _ = _ := by ring
    _ = (T.card : ℝ) * (D : ℝ)^8 := by simp [nsmul_eq_mul]
    _ ≤ (D : ℝ)^2 * (D : ℝ)^8 := by gcongr; exact_mod_cast hcard
    _ = _ := by ring

theorem siftedSum_le_mass_div_G_add_error (b : BoundingSieve) (D : ℕ)
    (hD : 1 ≤ D)
    (hnu : ∀ a, a ∣ b.prodPrimes → (b.nu a)⁻¹ ≤ (a : ℝ))
    (hrem : ∀ d, d ∣ b.prodPrimes → |b.rem d| ≤ (d : ℝ)) :
    b.siftedSum ≤ b.totalMass / selbergG b D + (D : ℝ)^10 := by
  have h := b.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (selbergW b D))
    (BoundingSieve.upperMoebius_lambdaSquared _ (selbergW_one b D hD))
  rw [selbergW_mainSum b D hD, ← div_eq_mul_inv] at h
  exact h.trans (add_le_add_right (selbergW_errSum_le b D hD hnu hrem) _)

end Erdos1950



namespace Erdos1950

open Finset Nat ArithmeticFunction

theorem rootCount_pos {ι : Type*} (d : ℕ) (hd : d ≠ 0)
    (s : Finset ι) (a : ι → ℕ) (hs : s.Nonempty) :
    0 < rootCount d s a := by
  let : NeZero d := ⟨hd⟩
  rw [rootCount_eq_card]
  apply card_pos.mpr
  obtain ⟨i, hi⟩ := hs
  refine ⟨(a i : ZMod d), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  unfold shiftProduct
  exact prod_eq_zero hi (sub_self _)

theorem rootCount_le {ι : Type*} (d : ℕ) (s : Finset ι) (a : ι → ℕ) :
    rootCount d s a ≤ d := by
  by_cases hd : d = 0
  · simp [rootCount, hd]
  let : NeZero d := ⟨hd⟩
  rw [rootCount_eq_card]
  calc
    _ ≤ (Finset.univ : Finset (ZMod d)).card := card_filter_le _ _
    _ = d := by simp

noncomputable def shiftDensity {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (rootCount p s a : ℝ) / p)

theorem shiftDensity_mult {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (shiftDensity s a).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

theorem shiftDensity_eq {ι : Type*} (d : ℕ) (hd : Squarefree d)
    (s : Finset ι) (a : ι → ℕ) :
    shiftDensity s a d = (rootCount d s a : ℝ) / d := by
  rw [shiftDensity, prodPrimeFactors_apply hd.ne_zero, prod_div_distrib,
    rootCount_squarefree d hd s a, Nat.cast_prod]
  have he : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [he]

theorem sum_image_fiber_card_ite (S : Finset ℕ) (f : ℕ → ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ y ∈ S.image f, if Q y then ((S.filter (fun t => f t = y)).card : ℝ) else 0) =
      ((S.filter (fun t => Q (f t))).card : ℝ) := by
  classical
  rw [← sum_filter, ← Nat.cast_sum]
  congr 1
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hn, _, hQ⟩
    exact ⟨hn,hQ⟩
  · rintro ⟨hn,hQ⟩
    exact ⟨hn, ⟨n,hn,rfl⟩,hQ⟩

/-- The concrete weighted sieve on the absolute product of integer shifts.
Multiplicity weights account for possible non-injectivity of the product. -/
noncomputable def shiftBoundingSieve {ι : Type*} (x P : ℕ) (hP : Squarefree P)
    (s : Finset ι) (a : ι → ℕ) (hs : s.Nonempty)
    (hroot : ∀ p : ℕ, p.Prime → p ∣ P → rootCount p s a < p) :
    BoundingSieve where
  support := (range x).image (shiftIntegerProduct s a)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights y := ((range x).filter (fun n => shiftIntegerProduct s a n = y)).card
  weights_nonneg := fun _ => by positivity
  totalMass := x
  nu := shiftDensity s a
  nu_mult := shiftDensity_mult s a
  nu_pos_of_prime := by
    intro p hp hpP
    rw [shiftDensity_eq p hp.squarefree]
    exact div_pos (by exact_mod_cast rootCount_pos p hp.ne_zero s a hs)
      (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpP
    rw [shiftDensity_eq p hp.squarefree]
    apply (div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
    exact_mod_cast hroot p hp hpP

theorem shiftBoundingSieve_multSum {ι : Type*} (x P d : ℕ) (hP : Squarefree P)
    (s : Finset ι) (a : ι → ℕ) (hs : s.Nonempty)
    (hroot : ∀ p : ℕ, p.Prime → p ∣ P → rootCount p s a < p) :
    (shiftBoundingSieve x P hP s a hs hroot).multSum d =
      ((range x).filter (fun n => d ∣ shiftIntegerProduct s a n)).card := by
  exact sum_image_fiber_card_ite (range x) (shiftIntegerProduct s a) (fun y => d ∣ y)

theorem shiftBoundingSieve_siftedSum {ι : Type*} (x P : ℕ) (hP : Squarefree P)
    (s : Finset ι) (a : ι → ℕ) (hs : s.Nonempty)
    (hroot : ∀ p : ℕ, p.Prime → p ∣ P → rootCount p s a < p) :
    (shiftBoundingSieve x P hP s a hs hroot).siftedSum =
      ((range x).filter (fun n => P.Coprime (shiftIntegerProduct s a n))).card := by
  exact sum_image_fiber_card_ite (range x) (shiftIntegerProduct s a) (fun y => P.Coprime y)

/-- Concrete prime-tuple sieve with only its logarithmic main term to estimate. -/
theorem shiftSieve_card_le {ι : Type*} (x P D : ℕ) (hP : Squarefree P)
    (hD : 1 ≤ D) (s : Finset ι) (a : ι → ℕ) (hs : s.Nonempty)
    (hroot : ∀ p : ℕ, p.Prime → p ∣ P → rootCount p s a < p) :
    (((range x).filter (fun n => P.Coprime (shiftIntegerProduct s a n))).card : ℝ) ≤
      (x : ℝ) / selbergG (shiftBoundingSieve x P hP s a hs hroot) D + (D : ℝ)^10 := by
  let b := shiftBoundingSieve x P hP s a hs hroot
  have hnu : ∀ d, d ∣ b.prodPrimes → (b.nu d)⁻¹ ≤ (d : ℝ) := by
    intro d hd
    have hsf := b.squarefree_of_dvd_prodPrimes hd
    change (shiftDensity s a d)⁻¹ ≤ _
    rw [shiftDensity_eq d hsf, inv_div]
    have hpos := rootCount_pos d hsf.ne_zero s a hs
    exact (div_le_self (by positivity) (by exact_mod_cast hpos))
  have hrem : ∀ d, d ∣ b.prodPrimes → |b.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hsf := b.squarefree_of_dvd_prodPrimes hd
    unfold BoundingSieve.rem
    change |(shiftBoundingSieve x P hP s a hs hroot).multSum d -
      shiftDensity s a d * (x : ℝ)| ≤ _
    rw [shiftBoundingSieve_multSum, shiftDensity_eq d hsf]
    have h := shiftIntegerProduct_discrepancy d x (Nat.pos_of_ne_zero hsf.ne_zero) s a
    have he : (rootCount d s a : ℝ) / d * x = (rootCount d s a : ℝ) * x / d := by ring
    rw [he]
    exact h.trans (by exact_mod_cast rootCount_le d s a)
  have h := siftedSum_le_mass_div_G_add_error b D hD hnu hrem
  change (shiftBoundingSieve x P hP s a hs hroot).siftedSum ≤ _ at h
  rwa [shiftBoundingSieve_siftedSum] at h

end Erdos1950



namespace Erdos1950

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def fullSelbergMass (b : BoundingSieve) : ℝ :=
  ∑ l ∈ b.prodPrimes.divisors, b.selbergTerms l

theorem fullSelbergMass_eq_prod (b : BoundingSieve) :
    fullSelbergMass b = ∏ p ∈ b.prodPrimes.primeFactors, (1-b.nu p)⁻¹ := by
  rw [fullSelbergMass, ← b.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree b.prodPrimes_squarefree]
  apply prod_congr rfl
  intro p hp
  have hp' := prime_of_mem_primeFactors hp
  have hlt := b.nu_lt_one_of_prime p hp' (dvd_of_mem_primeFactors hp)
  rw [b.selbergTerms_apply, hp'.primeFactors, prod_singleton]
  field_simp [show 1 - b.nu p ≠ 0 by linarith]
  ring

theorem sum_over_divisor_multiples_factor (P p : ℕ) (hP : P ≠ 0)
    (hp : p ∣ P) (F : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if p ∣ d then F d else 0) =
      ∑ e ∈ (P/p).divisors, F (p*e) := by
  rw [← sum_filter]
  have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero hP hp
  have hPp0 : P/p ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hp
    rw [h, zero_mul] at this
    exact hP this.symm
  apply sum_bij (fun d _ => d/p)
  · intro d hd
    obtain ⟨hd,hpd⟩ := mem_filter.mp hd
    have hdP := dvd_of_mem_divisors hd
    refine mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hp).mpr ?_, hPp0⟩
    rwa [Nat.mul_div_cancel' hpd]
  · intro a ha c hc h
    have hap := (mem_filter.mp ha).2
    have hcp := (mem_filter.mp hc).2
    have ha' := Nat.mul_div_cancel' hap
    have hc' := Nat.mul_div_cancel' hcp
    rw [h] at ha'
    exact ha'.symm.trans hc'
  · intro e he
    have heP := (Nat.dvd_div_iff_mul_dvd hp).mp (dvd_of_mem_divisors he)
    refine ⟨p*e, mem_filter.mpr ⟨mem_divisors.mpr ⟨heP,hP⟩,dvd_mul_right _ _⟩, ?_⟩
    rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp0)]
  · intro d hd
    rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]

theorem selbergTerms_prime (b : BoundingSieve) (p : ℕ) (hp : p.Prime) :
    b.selbergTerms p = b.nu p * (1-b.nu p)⁻¹ := by
  rw [b.selbergTerms_apply, hp.primeFactors, prod_singleton]

theorem selbergMass_prime_slice (b : BoundingSieve) (p : ℕ) (hp : p.Prime)
    (hpP : p ∣ b.prodPrimes) :
    (∑ d ∈ b.prodPrimes.divisors, if p ∣ d then b.selbergTerms d else 0) =
      b.nu p * fullSelbergMass b := by
  let P := b.prodPrimes
  have hP : P ≠ 0 := b.prodPrimes_ne_zero
  have hfac : p * (P/p) = P := Nat.mul_div_cancel' hpP
  have hs : Squarefree (p * (P/p)) := by rw [hfac]; exact b.prodPrimes_squarefree
  have hs' := Nat.squarefree_mul_iff.mp hs
  have hc : p.Coprime (P/p) := hs'.1
  have hq : Squarefree (P/p) := hs'.2.2
  have hslice : (∑ d ∈ P.divisors, if p ∣ d then b.selbergTerms d else 0) =
      b.selbergTerms p * ∑ e ∈ (P/p).divisors, b.selbergTerms e := by
    rw [sum_over_divisor_multiples_factor P p hP hpP, mul_sum]
    apply sum_congr rfl
    intro e he
    exact b.selbergTerms_isMultiplicative.map_mul_of_coprime (hc.coprime_dvd_right (dvd_of_mem_divisors he))
  have hmass : fullSelbergMass b = (1 + b.selbergTerms p) *
      ∑ e ∈ (P/p).divisors, b.selbergTerms e := by
    rw [fullSelbergMass, ← b.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree b.prodPrimes_squarefree,
      ← b.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree hq]
    change (∏ q ∈ P.primeFactors, (1 + b.selbergTerms q)) =
      (1+b.selbergTerms p) * ∏ q ∈ (P/p).primeFactors, (1+b.selbergTerms q)
    conv_lhs => rw [← hfac, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, singleton_union]
    rw [prod_insert]
    exact fun h => (hp.coprime_iff_not_dvd.mp hc) (dvd_of_mem_primeFactors h)
  have he : b.selbergTerms p = b.nu p * (1 + b.selbergTerms p) := by
    rw [selbergTerms_prime b p hp]
    have hn := b.nu_lt_one_of_prime p hp hpP
    field_simp [show 1 - b.nu p ≠ 0 by linarith]
    ring
  change (∑ d ∈ P.divisors, if p ∣ d then b.selbergTerms d else 0) = _
  rw [hslice, hmass]
  conv_lhs => rw [he]
  ring

theorem log_eq_sum_primeFactors_of_squarefree (d : ℕ) (hd : Squarefree d) :
    Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
  have he : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [← he, Real.log_prod]
  intro p hp
  exact_mod_cast (prime_of_mem_primeFactors hp).ne_zero

theorem selbergMass_log_sum (b : BoundingSieve) :
    (∑ d ∈ b.prodPrimes.divisors, b.selbergTerms d * Real.log (d : ℝ)) =
      fullSelbergMass b * (∑ p ∈ b.prodPrimes.primeFactors, b.nu p * Real.log (p : ℝ)) := by
  classical
  calc
    _ = ∑ d ∈ b.prodPrimes.divisors, ∑ p ∈ b.prodPrimes.primeFactors,
        if p ∣ d then b.selbergTerms d * Real.log (p : ℝ) else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [log_eq_sum_primeFactors_of_squarefree d (b.squarefree_of_mem_divisors_prodPrimes hd),
        ← Nat.primeFactors_filter_dvd_of_dvd b.prodPrimes_ne_zero (dvd_of_mem_divisors hd),
        mul_sum, sum_filter]
    _ = ∑ p ∈ b.prodPrimes.primeFactors, ∑ d ∈ b.prodPrimes.divisors,
        if p ∣ d then b.selbergTerms d * Real.log (p : ℝ) else 0 := sum_comm
    _ = ∑ p ∈ b.prodPrimes.primeFactors, (b.nu p * fullSelbergMass b) * Real.log (p : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, ← sum_mul, sum_filter,
        selbergMass_prime_slice b p (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

/-- A logarithmic moment estimate retains at least half the Euler mass below D. -/
theorem selbergG_ge_half_mass (b : BoundingSieve) (D : ℕ) (hD : 1 < D)
    (hlog : (∑ p ∈ b.prodPrimes.primeFactors, b.nu p * Real.log (p : ℝ)) ≤
      Real.log (D : ℝ) / 2) :
    fullSelbergMass b / 2 ≤ selbergG b D := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hmass : 0 ≤ fullSelbergMass b := by
    unfold fullSelbergMass
    exact sum_nonneg (fun d hd => (b.selbergTerms_pos (dvd_of_mem_divisors hd)).le)
  have htail : (∑ d ∈ b.prodPrimes.divisors, if D < d then b.selbergTerms d else 0) *
      Real.log (D : ℝ) ≤
      ∑ d ∈ b.prodPrimes.divisors, b.selbergTerms d * Real.log (d : ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro d hd
    have hdpos := b.selbergTerms_pos (dvd_of_mem_divisors hd)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast h.le)) hdpos.le
    · rw [zero_mul]
      exact mul_nonneg hdpos.le (Real.log_nonneg (by exact_mod_cast pos_of_mem_divisors hd))
  have hpart : selbergG b D +
      (∑ d ∈ b.prodPrimes.divisors, if D < d then b.selbergTerms d else 0) = fullSelbergMass b := by
    rw [selbergG, ← sum_add_distrib, fullSelbergMass]
    apply sum_congr rfl
    intro d hd
    by_cases h : d ≤ D
    · simp [h, not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  rw [selbergMass_log_sum] at htail
  have htail2 := htail.trans (mul_le_mul_of_nonneg_left hlog hmass)
  have ht := (le_div_iff₀ hlogD).mpr htail2
  have hratio : fullSelbergMass b * (Real.log (D : ℝ) / 2) / Real.log (D : ℝ) =
      fullSelbergMass b / 2 := by field_simp
  rw [hratio] at ht
  linarith

end Erdos1950



namespace Erdos1950

open Finset Nat

/-- Finite Euler product dominates the initial harmonic sum, even at s=1.
Use only the convergent geometric product on finitely many prime factors. -/
theorem log_le_prime_euler_product (z : ℕ) :
    Real.log ((z+1 : ℕ) : ℝ) ≤
      ∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro m n; simp [Nat.cast_mul, mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have heuler := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (z+1)
  let e : ↥(range z) ↪ ↥((z+1).smoothNumbers) :=
    { toFun := fun i => ⟨i.val + 1, mem_smoothNumbers_of_lt (by omega)
        (by have := mem_range.mp i.property; omega)⟩
      inj' := by intro i j h; apply Subtype.ext; have he := congrArg Subtype.val h; exact Nat.add_right_cancel he }
  have hsum := heuler.2.summable.sum_le_tsum (Finset.univ.map e) (fun i _ => by
    change 0 ≤ (i.val : ℝ)⁻¹
    positivity)
  rw [heuler.2.tsum_eq, sum_map] at hsum
  change (∑ i : ↥(range z), ((i.val+1 : ℕ) : ℝ)⁻¹) ≤
    ∏ p ∈ (z+1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ at hsum
  have hcoe := Finset.sum_coe_sort (range z) (fun i : ℕ => ((i+1 : ℕ) : ℝ)⁻¹)
  rw [hcoe] at hsum
  have hpr : (z+1).primesBelow = z.primesLE := by
    ext p
    simp [Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [hpr] at hsum
  calc
    _ ≤ (harmonic z : ℝ) := log_add_one_le_harmonic z
    _ = ∑ i ∈ range z, ((i+1 : ℕ) : ℝ)⁻¹ := by
      simp [harmonic]
    _ ≤ _ := hsum

/-- A finite elementary correction factor for each omitted prime. -/
theorem inv_one_sub_inv_pow_le (k p : ℕ) (hp : 2 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹)^k ≤ 1 + ((3 : ℝ)^k - 1) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hbase : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / p := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    field_simp [hp0.ne']
    nlinarith
  have hpow : (1 + 2 / (p : ℝ))^k ≤ 1 + ((3 : ℝ)^k - 1) / p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have hB : 0 ≤ (3 : ℝ)^k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      have ht : (0 : ℝ) ≤ 1 / p := by positivity
      have ht1 : (1 : ℝ) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
      have h := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + 2 / (p : ℝ))
      have hh := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hB ht)
      calc
        _ ≤ (1 + ((3 : ℝ)^k - 1) / p) * (1 + 2 / p) := h
        _ ≤ _ := by
          simp only [div_eq_mul_inv, one_mul] at hh ⊢
          nlinarith
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hbase k).trans hpow

end Erdos1950



namespace Erdos1950

open Finset Nat ArithmeticFunction

/-- Elementary weighted prime bound, using only the number of multiples and
the von Mangoldt divisor identity, rather than a prime number theorem. -/
theorem sum_prime_log_div_le (z : ℕ) (hz : 1 ≤ z) :
    (∑ p ∈ z.primesLE, Real.log (p : ℝ) / p) ≤ 2 * Real.log (z : ℝ) := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hcount (p : ℕ) :
      (∑ m ∈ range z, if p ∣ m+1 then Real.log (p : ℝ) else 0) =
        (z/p : ℕ) * Real.log (p : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
  have hsum : (∑ p ∈ z.primesLE, (z/p : ℕ) * Real.log (p : ℝ)) ≤
      (z : ℝ) * Real.log (z : ℝ) := by
    calc
      _ = ∑ p ∈ z.primesLE, ∑ m ∈ range z, if p ∣ m+1 then Real.log (p : ℝ) else 0 := by
        apply sum_congr rfl
        intro p hp
        exact (hcount p).symm
      _ = ∑ m ∈ range z, ∑ p ∈ z.primesLE, if p ∣ m+1 then Real.log (p : ℝ) else 0 := sum_comm
      _ ≤ ∑ m ∈ range z, Real.log ((m+1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro m hm
        rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
        have hsub : (z.primesLE.filter (fun p => p ∣ m+1)) ⊆ (m+1).divisors := by
          intro p hp
          exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, by omega⟩
        calc
          _ = ∑ p ∈ z.primesLE.filter (fun p => p ∣ m+1), ArithmeticFunction.vonMangoldt p := by
            apply sum_congr rfl
            intro p hp
            exact (ArithmeticFunction.vonMangoldt_apply_prime (prime_of_mem_primesLE (mem_filter.mp hp).1)).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ m ∈ range z, Real.log (z : ℝ) := by
        apply sum_le_sum
        intro m hm
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hm))
      _ = _ := by simp [nsmul_eq_mul]
  have hterm (p : ℕ) (hp : p ∈ z.primesLE) :
      (z : ℝ) * (Real.log (p : ℝ) / p) ≤ 2 * ((z/p : ℕ) * Real.log (p : ℝ)) := by
    have hp' := prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hq : 1 ≤ z/p := Nat.div_pos (le_of_mem_primesLE hp) hp'.pos
    have hnat : z ≤ 2 * (z/p) * p := by
      have h := Nat.mod_add_div z p
      have hm := Nat.mod_lt z hp'.pos
      have hl : p ≤ p*(z/p) := by
        simpa using Nat.mul_le_mul_left p hq
      nlinarith
    have hreal : (z : ℝ) / p ≤ 2 * (z/p : ℕ) := by
      apply (div_le_iff₀ hp0).mpr
      exact_mod_cast hnat
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have h := mul_le_mul_of_nonneg_right hreal hlog
    calc
      _ = ((z : ℝ) / p) * Real.log (p : ℝ) := by ring
      _ ≤ (2 * (z/p : ℕ)) * Real.log (p : ℝ) := h
      _ = _ := by ring
  have h := sum_le_sum hterm
  rw [← mul_sum, ← mul_sum] at h
  have h2 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

end Erdos1950



namespace Erdos1950

open scoped BigOperators

noncomputable def goodTuplePrimes {k x : ℕ} (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (z : ℕ) :
    Finset ℕ := (Nat.primesLE z).filter (fun p ↦ k < p ∧ p ∉ (tupleCollision t).primeFactors)

lemma tupleCollision_ne_zero {k L : ℕ} (t : Fin k ↪ ↥(Finset.range L)) : tupleCollision t ≠ 0 := by
  unfold tupleCollision collisionProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hlt := (Finset.mem_filter.mp hab).2
  have hp : (2 : ℕ) ≤ 2^(ab.2-ab.1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ ab.2-ab.1 from by omega)
  omega

lemma roots_of_goodTuplePrime {k x z : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) {p : ℕ} (hp : p ∈ goodTuplePrimes t z) :
    rootCount p (Finset.univ : Finset (Fin k)) (fun i ↦ 2^((t i).val)) = k := by
  classical
  unfold goodTuplePrimes at hp
  obtain ⟨hp, hkp, hbad⟩ := Finset.mem_filter.mp hp
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hp2 : p ≠ 2 := by omega
  letI : Fact p.Prime := ⟨hp'⟩
  letI : NeZero p := ⟨hp'.ne_zero⟩
  rw [rootCount_eq_card, rootResidues_prime]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ p).mp he
    apply t.injective
    apply Subtype.ext
    rcases lt_trichotomy (t i).val (t j).val with hij | hij | hji
    · exfalso
      apply hbad
      have hd : p ∣ tupleCollision t := (prime_dvd_collisionProduct_iff hp' hp2 _).2
        ⟨(t i).val, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (t j).val, Finset.mem_image_of_mem _ (Finset.mem_univ _), hij, hm⟩
      exact Nat.mem_primeFactors.mpr ⟨hp',hd,tupleCollision_ne_zero t⟩
    · exact hij
    · exfalso
      apply hbad
      have hd : p ∣ tupleCollision t := (prime_dvd_collisionProduct_iff hp' hp2 _).2
        ⟨(t j).val, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (t i).val, Finset.mem_image_of_mem _ (Finset.mem_univ _), hji, hm.symm⟩
      exact Nat.mem_primeFactors.mpr ⟨hp',hd,tupleCollision_ne_zero t⟩

lemma primeFactors_prod_goodTuplePrimes {k x : ℕ}
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (z : ℕ) :
    (∏ p ∈ goodTuplePrimes t z, p).primeFactors = goodTuplePrimes t z :=
  Nat.primeFactors_prod (fun p hp ↦ (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)

lemma squarefree_prod_goodTuplePrimes {k x : ℕ}
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (z : ℕ) :
    Squarefree (∏ p ∈ goodTuplePrimes t z, p) := by
  have hp (p : ℕ) (h : p ∈ goodTuplePrimes t z) : p.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).2
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p h ↦ (hp p h).squarefree)
  intro p h q hq hne
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hp p h) (hp q hq)).mpr hne

theorem tupleSievedCount_le_shiftIntegerSieve {k x z : ℕ}
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (hz : z ≤ x.sqrt) :
    tupleSievedCount k x t ≤
      ((Finset.range (x+1)).filter (fun n ↦
       (∏ p ∈ goodTuplePrimes t z,p).Coprime
          (shiftIntegerProduct Finset.univ (fun i ↦ 2^((t i).val)) n))).card := by
  classical
  unfold tupleSievedCount
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,hprime,hl⟩ := Finset.mem_filter.mp hn
  have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by omega),?_⟩
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  have hs := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  apply (hs.2.coprime_iff_not_dvd).mpr
  exact large_prime_shifts_avoid_prime Finset.univ _ _ _ hs.2
    (fun i _ ↦ (Finset.mem_filter.mp (hprime i)).2.2)
    (fun i _ ↦ hs.1.trans_lt (hz.trans_lt (hl i)))

end Erdos1950



namespace Erdos1950

open scoped BigOperators

lemma prime_sieve_factor_pow_le {p : ℝ} (k : ℕ) (hp : (k : ℝ) < p) (h2 : 2 ≤ p) :
    ((1-1/p)⁻¹)^k ≤ (1-(k : ℝ)/p)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hi : 1/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have he := one_add_mul_le_pow (a := -(1/p)) (show -2 ≤ -(1/p) by linarith) k
  have h : 1-(k : ℝ)/p ≤ (1-1/p)^k := by
    calc
      _ = 1 + (k : ℝ) * -(1/p) := by ring
      _ ≤ _ := by simpa only [sub_eq_add_neg] using he
  rw [inv_pow]
  exact inv_anti₀ (sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by simpa using hp))) h

lemma prime_sieve_bad_factor_le {p : ℝ} (k : ℕ) (h2 : 2 ≤ p) :
    ((1-1/p)⁻¹)^k ≤ 1+(3^k-1)/p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have h : (1-1/p)⁻¹ ≤ 1+2/p := by
    have he : (1-1/p)⁻¹ = 1+1/(p-1) := by
      field_simp [hp0.ne',hp1.ne']
      <;> ring
    rw [he]
    refine add_le_add le_rfl ?_
    exact (div_le_div_iff₀ hp1 hp0).mpr (by nlinarith)
  have hn : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hn) h k).trans ?_
  have h3 : (1 : ℝ) + 2 = 3 := by norm_num
  simpa only [h3] using (one_add_div_pow_le (B := 2) (by norm_num) (by linarith : 1 ≤ p) k)

/-- Quotient-free form of the Euler-product loss when omitting bad or
small primes. The bad set can afterwards be enlarged to all divisors of
the collision product and the finitely many small primes. -/
theorem full_euler_pow_le_good_mul_bad (k : ℕ) (P : Finset ℕ) (good : ℕ → Prop)
    [DecidablePred good] (hP : ∀ p ∈ P, 2 ≤ p)
    (hg : ∀ p ∈ P, good p → k < p) :
    (∏ p ∈ P,(1-1/(p : ℝ))⁻¹)^k ≤
      (∏ p ∈ P.filter good,(1-(k : ℝ)/(p : ℝ))⁻¹) *
        ∏ p ∈ P.filter (fun p ↦ ¬good p), (1+(3^k-1)/(p : ℝ)) := by
  rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not P good]
  have hbase (p : ℕ) (hp : p ∈ P) : 0 ≤ (((1-1/(p : ℝ))⁻¹)^k) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hdiv := (div_le_iff₀ hp0).mpr (show (1 : ℝ) ≤ 1*(p : ℝ) by linarith)
    exact pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hdiv)) _
  apply mul_le_mul
  · apply Finset.prod_le_prod (fun p hp ↦ hbase p (Finset.mem_filter.mp hp).1)
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact prime_sieve_factor_pow_le k (by exact_mod_cast hg p hp'.1 hp'.2) (by exact_mod_cast hP p hp'.1)
  · apply Finset.prod_le_prod (fun p hp ↦ hbase p (Finset.mem_filter.mp hp).1)
    intro p hp
    exact prime_sieve_bad_factor_le k (by exact_mod_cast hP p (Finset.mem_filter.mp hp).1)
  · exact Finset.prod_nonneg (fun p hp ↦ hbase p (Finset.mem_filter.mp hp).1)
  · apply Finset.prod_nonneg
    intro p hp
    obtain ⟨hp,hgood⟩ := Finset.mem_filter.mp hp
    have hlt : (k : ℝ) < p := by exact_mod_cast hg p hp hgood
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := hP p hp; omega)
    have hdiv := (div_lt_iff₀ hp0).mpr (show (k : ℝ) < 1*(p : ℝ) by simpa using hlt)
    exact inv_nonneg.mpr (sub_nonneg.mpr hdiv.le)

end Erdos1950


namespace Erdos1950

open scoped BigOperators

/-- All excluded prime factors from a sift are accounted for by a fixed
small-prime loss and the Euler factor of the exponent collision product. -/
theorem full_euler_pow_le_good_mul_collision (k z D : ℕ) :
    (∏ p ∈ Nat.primesLE z,(1-1/(p : ℝ))⁻¹)^k ≤
      (∏ p ∈ (Nat.primesLE z).filter (fun p ↦ k < p ∧ p ∉ D.primeFactors),
        (1-(k : ℝ)/(p : ℝ))⁻¹) *
      ((∏ p ∈ Nat.primesLE k, (1+(3^k-1)/(p : ℝ))) *
       ∏ p ∈ D.primeFactors,(1+(3^k-1)/(p : ℝ))) := by
  classical
  let gg (p : ℕ) := k < p ∧ p ∉ D.primeFactors
  let w (p : ℕ) : ℝ := 1+(3^k-1)/(p : ℝ)
  let A := Nat.primesLE k
  let B := D.primeFactors
  have hw (p : ℕ) : 1 ≤ w p := by
    dsimp [w]
    have hn : (0 : ℝ) ≤ (3 : ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    linarith [div_nonneg hn (show 0 ≤ (p : ℝ) by positivity)]
  have hs : (Nat.primesLE z).filter (fun p ↦ ¬gg p) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
    by_cases hkp : k < p
    · exact Finset.mem_union.mpr (Or.inr (by by_contra hb; exact hh ⟨hkp,hb⟩))
    · exact Finset.mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr
        ⟨le_of_not_gt hkp,(Nat.mem_primesLE.mp hp).2⟩))
  apply (full_euler_pow_le_good_mul_bad k (Nat.primesLE z) gg
    (fun p hp ↦ (Nat.mem_primesLE.mp hp).2.two_le) (fun _ _ hp ↦ hp.1)).trans
  apply mul_le_mul_of_nonneg_left
  · apply (Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p _ ↦ zero_le_one.trans (hw p)) (fun p _ _ ↦ hw p)).trans
    rw [← Finset.prod_union_inter]
    apply le_mul_of_one_le_right
      (Finset.prod_nonneg (fun p _ ↦ zero_le_one.trans (hw p)))
    have hh : (∏ _p ∈ (A∩B), (1 : ℝ)) ≤ ∏ p ∈ (A∩B), w p :=
      Finset.prod_le_prod (by simp) (fun p _ ↦ hw p)
    simpa using hh
  · apply Finset.prod_nonneg
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2.1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa using (show (k : ℝ) ≤ p by exact_mod_cast hh.le)))

end Erdos1950



namespace Erdos1950

open scoped BigOperators

lemma goodTupleRootCount_lt {k x z : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) :
    ∀ p : ℕ, p.Prime → p ∣ (∏ q ∈ goodTuplePrimes t z,q) →
      rootCount p (Finset.univ : Finset (Fin k)) (fun i ↦ 2^((t i).val)) < p := by
  intro p hp hpd
  have hn := (squarefree_prod_goodTuplePrimes t z).ne_zero
  have hp' : p ∈ goodTuplePrimes t z := by
    rw [← primeFactors_prod_goodTuplePrimes]
    exact Nat.mem_primeFactors.mpr ⟨hp,hpd,hn⟩
  rw [roots_of_goodTuplePrime hk t hp']
  exact (Finset.mem_filter.mp hp').2.1

noncomputable def goodTupleSieve {k x : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (z : ℕ) : BoundingSieve :=
  shiftBoundingSieve (x+1) (∏ p ∈ goodTuplePrimes t z,p)
    (squarefree_prod_goodTuplePrimes t z) Finset.univ (fun i ↦ 2^((t i).val))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (goodTupleRootCount_lt hk t)

lemma goodTupleSieve_nu {k x z : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) {p : ℕ} (hp : p ∈ goodTuplePrimes t z) :
    (goodTupleSieve hk t z).nu p = (k : ℝ)/p := by
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  change shiftDensity Finset.univ (fun i ↦ 2^((t i).val)) p = _
  rw [shiftDensity_eq p hprime.squarefree, roots_of_goodTuplePrime hk t hp]

lemma goodTupleSieve_primeFactors {k x : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (z : ℕ) :
    (goodTupleSieve hk t z).prodPrimes.primeFactors = goodTuplePrimes t z :=
  primeFactors_prod_goodTuplePrimes t z

lemma goodTupleSieve_bound {k x : ℕ} (hk : 2 ≤ k)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) {z D : ℕ}
    (hz : z ≤ x.sqrt) (hD : 1 ≤ D) :
    (tupleSievedCount k x t : ℝ) ≤
      ((x+1 : ℕ) : ℝ) / selbergG (goodTupleSieve hk t z) D + (D : ℝ)^10 := by
  have hh : (tupleSievedCount k x t : ℝ) ≤
      (((Finset.range (x+1)).filter (fun n ↦
       (∏ p ∈ goodTuplePrimes t z,p).Coprime
          (shiftIntegerProduct Finset.univ (fun i ↦ 2^((t i).val)) n))).card : ℝ) := by
    exact_mod_cast tupleSievedCount_le_shiftIntegerSieve t hz
  exact hh.trans (shiftSieve_card_le _ _ _ (squarefree_prod_goodTuplePrimes t z) hD
    Finset.univ (fun i ↦ 2^((t i).val)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (goodTupleRootCount_lt hk t))

noncomputable def smallSieveLoss (k : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE k, (1+(3^k-1)/(p : ℝ))

noncomputable def tupleSieveLoss {k x : ℕ}
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) : ℝ :=
  ∏ p ∈ (tupleCollision t).primeFactors, (1+(3^k-1)/(p : ℝ))

lemma smallSieveLoss_ge_one (k : ℕ) : 1 ≤ smallSieveLoss k := by
  unfold smallSieveLoss
  have hB : 0 ≤ (3 : ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hh : (∏ _p ∈ Nat.primesLE k,(1 : ℝ)) ≤
      ∏ p ∈ Nat.primesLE k, (1+(3^k-1)/(p : ℝ)) :=
    Finset.prod_le_prod (by simp) (fun p _ ↦ by linarith [div_nonneg hB (show 0 ≤ (p : ℝ) by positivity)])
  simpa using hh

lemma tupleSieveLoss_ge_one {k x : ℕ} (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) :
    1 ≤ tupleSieveLoss t := by
  unfold tupleSieveLoss
  have hB : 0 ≤ (3 : ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hh : (∏ _p ∈ (tupleCollision t).primeFactors,(1 : ℝ)) ≤
      ∏ p ∈ (tupleCollision t).primeFactors, (1+(3^k-1)/(p : ℝ)) :=
    Finset.prod_le_prod (by simp) (fun p _ ↦ by linarith [div_nonneg hB (show 0 ≤ (p : ℝ) by positivity)])
  simpa using hh

theorem goodTupleSieve_main_lower {k x z : ℕ} (hk : 2 ≤ k) (hz : 2 ≤ z)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) :
    Real.log (z : ℝ)^k ≤
      (2*smallSieveLoss k)*(tupleSieveLoss t)*
        selbergG (goodTupleSieve hk t z) (z^(4*k)) := by
  let b := goodTupleSieve hk t z
  let D := z^(4*k)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hD : 1 < D := one_lt_pow₀ (by omega : 1 < z) (by dsimp; omega)
  have hlog : (∑ p ∈ b.prodPrimes.primeFactors, b.nu p * Real.log (p : ℝ)) ≤ Real.log (D : ℝ)/2 := by
    rw [show b.prodPrimes.primeFactors = goodTuplePrimes t z from goodTupleSieve_primeFactors hk t z]
    calc
      _ = ∑ p ∈ goodTuplePrimes t z, (k : ℝ)*(Real.log (p : ℝ)/p) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [show b.nu p = (k : ℝ)/p from goodTupleSieve_nu hk t hp]
        ring
      _ ≤ ∑ p ∈ Nat.primesLE z,(k : ℝ)*(Real.log (p : ℝ)/p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ ↦ mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
      _ = (k : ℝ)*(∑ p ∈ Nat.primesLE z,Real.log (p : ℝ)/p) := (Finset.mul_sum ..).symm
      _ ≤ (k : ℝ)*(2*Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_prime_log_div_le z (by omega)) (by positivity)
      _ = _ := by dsimp [D]; rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hhalf := selbergG_ge_half_mass b D hD hlog
  have hfull : fullSelbergMass b = ∏ p ∈ goodTuplePrimes t z, (1-(k : ℝ)/p)⁻¹ := by
    rw [fullSelbergMass_eq_prod, show b.prodPrimes.primeFactors = goodTuplePrimes t z from goodTupleSieve_primeFactors hk t z]
    apply Finset.prod_congr rfl
    intro p hp
    rw [show b.nu p = (k : ℝ)/p from goodTupleSieve_nu hk t hp]
  have hEuler := full_euler_pow_le_good_mul_collision k z (tupleCollision t)
  change (∏ p ∈ Nat.primesLE z,(1-1/(p : ℝ))⁻¹)^k ≤
    (∏ p ∈ goodTuplePrimes t z,(1-(k : ℝ)/p)⁻¹) *
      (smallSieveLoss k * tupleSieveLoss t) at hEuler
  rw [← hfull] at hEuler
  have hlogE : Real.log (z : ℝ) ≤ ∏ p ∈ Nat.primesLE z,(1-1/(p : ℝ))⁻¹ := by
    apply (Real.log_le_log hz0 (show (z : ℝ) ≤ ((z+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ z)).trans
    simpa only [one_div] using log_le_prime_euler_product z
  have hsmall := smallSieveLoss_ge_one k
  have hlarge := tupleSieveLoss_ge_one t
  change _ ≤ (2*smallSieveLoss k)*(tupleSieveLoss t)*selbergG b D
  calc
    _ ≤ (∏ p ∈ Nat.primesLE z,(1-1/(p : ℝ))⁻¹)^k :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogE _
    _ ≤ fullSelbergMass b * (smallSieveLoss k * tupleSieveLoss t) := hEuler
    _ ≤ (2*selbergG b D) * (smallSieveLoss k * tupleSieveLoss t) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
    _ = _ := by ring

end Erdos1950



namespace Erdos1950

open Filter

/-- Select a natural prime cutoff and an integer sieve level, with explicit
logarithmic and square-root bounds at large x. -/
theorem eventual_sieve_scale (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop,
      let a := (1 : ℝ)/(80*(k : ℝ))
      let z := ⌊x^a⌋₊
      let D := z^(4*k)
      2 ≤ z ∧ ((z : ℝ)^2 ≤ x) ∧ ((D : ℝ)^10 ≤ x^((1 : ℝ)/2)) ∧
        (a/2)*Real.log x ≤ Real.log (z : ℝ) := by
  let a := (1 : ℝ)/(80*(k : ℝ))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : a ≤ 1/2 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < 80*(k : ℝ))).mpr
    linarith
  have hta := (tendsto_rpow_atTop ha).eventually_ge_atTop (4 : ℝ)
  filter_upwards [hta,eventually_ge_atTop (1 : ℝ)] with x hy hx
  let y := x^a
  let z := ⌊y⌋₊
  let D := z^(4*k)
  have hy0 : 0 < y := by change 4 ≤ y at hy; linarith
  have hy4 : 4 ≤ y := hy
  have hzu : (z : ℝ) ≤ y := Nat.floor_le hy0.le
  have hzl : y - 1 ≤ (z : ℝ) := by
    have hh := Nat.lt_floor_add_one y
    change y < (z : ℝ)+1 at hh
    linarith
  have hz2 : 2 ≤ z := by exact_mod_cast (show (2 : ℝ) ≤ (z : ℝ) by linarith)
  have hz0 : 0 < (z : ℝ) := by positivity
  have hx0 : 0 < x := by linarith
  change 2 ≤ z ∧ ((z : ℝ)^2 ≤ x) ∧ ((D : ℝ)^10 ≤ x^((1 : ℝ)/2)) ∧
    (a/2)*Real.log x ≤ Real.log (z : ℝ)
  refine ⟨hz2,?_,?_,?_⟩
  · have hh : (z : ℝ) ≤ x^((1 : ℝ)/2) :=
      hzu.trans (Real.rpow_le_rpow_of_exponent_le hx ha2)
    calc
      _ ≤ (x^((1 : ℝ)/2))^2 := pow_le_pow_left₀ (by positivity) hh _
      _ = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
  · have he : a * ((4*k*10 : ℕ) : ℝ) = 1/2 := by
      dsimp [a]
      push_cast
      field_simp [hk0.ne']
      <;> ring
    calc
      _ = (z : ℝ)^(4*k*10) := by dsimp [D]; rw [Nat.cast_pow, ← pow_mul]
      _ ≤ y^(4*k*10) := pow_le_pow_left₀ (by positivity) hzu _
      _ = _ := by
        dsimp [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,he]
  · have hzhalf : y/2 ≤ (z : ℝ) := by linarith
    have hlog := Real.log_le_log (show 0 < y/2 by positivity) hzhalf
    rw [Real.log_div hy0.ne' (by norm_num)] at hlog
    have hlogy : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy4
    have h4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    rw [h4] at hlogy
    have he : Real.log y = a*Real.log x := Real.log_rpow hx0 _
    linarith

end Erdos1950


namespace Erdos1950

open Filter

theorem eventual_nat_sieve_scale (k : ℕ) (hk : 0 < k) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ∃ z : ℕ, 2 ≤ z ∧ z ≤ x.sqrt ∧
        (((z^(4*k) : ℕ) : ℝ)^10 ≤ (x : ℝ)^((1 : ℝ)/2)) ∧
          (1/(160*(k : ℝ)))*Real.log x ≤ Real.log (z : ℝ) := by
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventual_sieve_scale k hk)
  obtain ⟨X,hX⟩ := eventually_atTop.mp hh
  refine ⟨X,fun x hx ↦ ?_⟩
  let a := (1 : ℝ)/(80*(k : ℝ))
  let z := ⌊(x : ℝ)^a⌋₊
  let D := z^(4*k)
  have he := hX x hx
  change 2 ≤ z ∧ ((z : ℝ)^2 ≤ x) ∧ ((D : ℝ)^10 ≤ (x : ℝ)^((1 : ℝ)/2)) ∧
    (a/2)*Real.log (x : ℝ) ≤ Real.log (z : ℝ) at he
  refine ⟨z,he.1,Nat.le_sqrt.mpr (by rw [← pow_two]; exact_mod_cast he.2.1),he.2.2.1,?_⟩
  have h : (1/(160*(k : ℝ)) : ℝ) = a/2 := by dsimp [a]; ring
  simpa only [h] using he.2.2.2

end Erdos1950



namespace Erdos1950

open scoped BigOperators

lemma tupleSievedCount_le_cutoff (k x : ℕ)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) :
    tupleSievedCount k x t ≤ x := by
  unfold tupleSievedCount
  refine (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans ?_)
  simp

/-- Finite initial cutoffs do not obstruct the uniform statement submitted
as the remaining sieve subproblem. Both constants remain independent of x. -/
theorem pointwise_sieve_uniform_of_eventual (k X : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ (x : ℕ) (_ : X ≤ x) (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (A*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (C*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ)) := by
  let D : ℝ := ((Nat.log 2 X+1 : ℕ) : ℝ)^k
  let C := max A D
  refine ⟨C, hA.trans (le_max_left _ _),fun x t ↦ ?_⟩
  let M : ℝ := ((Nat.log 2 x+1 : ℕ) : ℝ)^k
  let P := (tupleCollision t).primeFactors
  let W : ℝ := ∏ p ∈ P, (1+B/(p : ℝ))
  have hM : 0 < M := by dsimp [M]; positivity
  have hw : 1 ≤ W := by
    change 1 ≤ ∏ p ∈ P, (1+B/(p : ℝ))
    have hh : (∏ _p ∈ P, (1 : ℝ)) ≤ ∏ p ∈ P, (1+B/(p : ℝ)) :=
      Finset.prod_le_prod (by simp) (fun p _ ↦ by
        linarith [div_nonneg hB (show 0 ≤ (p : ℝ) by positivity)])
    simpa using hh
  change _ ≤ (C*x/M)*W
  by_cases hx : X ≤ x
  · have hh := hs x hx t
    change _ ≤ (A*x/M)*W at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) hM.le) (zero_le_one.trans hw))
  · have hm : M ≤ D := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (le_of_not_ge hx))
    have hx' : (x : ℝ) ≤ C*x/M := by
      apply (le_div_iff₀ hM).mpr
      rw [mul_comm (x : ℝ) M]
      exact mul_le_mul_of_nonneg_right (hm.trans (le_max_right _ _)) (by positivity)
    exact (by exact_mod_cast tupleSievedCount_le_cutoff k x t : (tupleSievedCount k x t : ℝ) ≤ x).trans
      (hx'.trans (le_mul_of_one_le_right (by dsimp [C]; positivity) hw))

end Erdos1950


namespace Erdos1950

open scoped BigOperators

lemma binary_exponent_range_le_log {x : ℕ} (hx : 2 ≤ x) :
    ((Nat.log 2 x+1 : ℕ) : ℝ) ≤ (2/Real.log 2)*Real.log x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2 ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hn := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^Nat.log 2 x by positivity)
    (show (2 : ℝ)^Nat.log 2 x ≤ x by exact_mod_cast hn)
  rw [Real.log_pow] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl2).mpr
  push_cast
  nlinarith

/-- Pin down the interface between (11)'s natural-log form and the exact
binary exponent cutoff: the change enlarges only the fixed constant. -/
theorem pointwise_sieve_uniform_of_log_bound (k X : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ (x : ℕ) (_ : X ≤ x) (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (A*x / (Real.log x)^k) * ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (C*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ)) := by
  let D := 2 / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  apply pointwise_sieve_uniform_of_eventual k (max X 2) (A := A*D^k) (by positivity) hB
  intro x hx t
  apply (hs x (le_trans (le_max_left _ _) hx) t).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun p pp ↦ by positivity))
  have hL : 0 < (((Nat.log 2 x+1 : ℕ) : ℝ)^k) := by positivity
  have h2x : 2 ≤ x := (le_max_right X 2).trans hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  apply (div_le_div_iff₀ (pow_pos hlog _) hL).mpr
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ ((Nat.log 2 x+1 : ℕ) : ℝ) by positivity)
    (binary_exponent_range_le_log h2x) k
  change _ ≤ (D * Real.log (x : ℝ))^k at hp
  rw [mul_pow] at hp
  calc
    _ ≤ (A*x) * (D^k * Real.log (x : ℝ)^k) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end Erdos1950


namespace Erdos1950

/-- An exponent zero cannot contribute to a large-prime odd tuple for
cutoffs at least four: the shifted prime would be even. -/
theorem tupleSievedCount_eq_zero_of_exponent_zero {k x : ℕ} (hx : 4 ≤ x)
    (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))) (i : Fin k) (hi : (t i).val = 0) :
    tupleSievedCount k x t = 0 := by
  unfold tupleSievedCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hn,hall,hlarge⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn,ho⟩ := Finset.mem_filter.mp hn
  have hp := (Finset.mem_filter.mp (hall i)).2.2
  have hhi := hlarge i
  rw [hi, pow_zero] at hp hhi
  have hn1 := (Finset.mem_Icc.mp hn).1
  have he : (n-1)%2 = 0 := by omega
  have hs : 2 ≤ x.sqrt := by
    exact Nat.le_sqrt.mpr (by norm_num; omega)
  have heq : n-1 = 2 := (hp.eq_two_or_odd).resolve_right (by omega)
  omega

end Erdos1950



namespace Erdos1950

/-- Combine the Selberg finite upper bound, the collision-adjusted
denominator lower bound, and the negligible polynomial remainder. -/
theorem sieve_pointwise_from_estimates (k : ℕ) {x G E A W N : ℝ}
    (hx : 2 ≤ x) (hG : 0 < G) (hA : 0 < A) (hW : 1 ≤ W)
    (hN : N ≤ x/G+E) (hmain : (Real.log x)^k ≤ A*W*G)
    (herr : E ≤ x/(Real.log x)^k) :
    N ≤ ((A+1)*x/(Real.log x)^k)*W := by
  have hw0 : 0 < W := by linarith
  have hl : 0 < (Real.log x)^k := pow_pos (Real.log_pos (by linarith)) _
  have hx0 : 0 ≤ x := by linarith
  have hfrac : x/G ≤ (A*x/(Real.log x)^k)*W := by
    rw [div_mul_eq_mul_div]
    refine (div_le_div_iff₀ hG hl).mpr ?_
    calc
      _ ≤ x*(A*W*G) := mul_le_mul_of_nonneg_left hmain hx0
      _ = _ := by ring
  calc
    _ ≤ x/G+E := hN
    _ ≤ (A*x/(Real.log x)^k)*W+x/(Real.log x)^k := add_le_add hfrac herr
    _ ≤ (A*x/(Real.log x)^k)*W+(x/(Real.log x)^k)*W :=
      add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg hx0 hl.le) hW)
    _ = _ := by ring

end Erdos1950



namespace Erdos1950

open Filter

/-- An intentionally loose polynomial remainder D^10 is harmless at
the level D = x^(1/20), eventually smaller than x/(log x)^k. -/
theorem selberg_error_le_main_scale (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (x^((1 : ℝ)/20))^10 ≤ x/(Real.log x)^k := by
  have hh := (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)/2) (k : ℝ)
    (by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hh,eventually_ge_atTop (2 : ℝ)] with x he hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have he' : (Real.log x)^k ≤ x^((1 : ℝ)/2) := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_nonneg hl.le, abs_of_nonneg (pow_nonneg hl.le _)] using he
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  norm_num
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  calc
    _ ≤ x^((1 : ℝ)/2) * x^((1 : ℝ)/2) :=
      mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0, show (1 : ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one]

end Erdos1950



namespace Erdos1950

open scoped BigOperators
open Filter

/-- Uniform large-prime tuple estimate. This is the formerly unresolved
analytic input in the odd-moment reduction. -/
theorem large_prime_tuple_sieve_checked (k : ℕ) (hk : 2 ≤ k) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (x : ℕ)
        (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      (tupleSievedCount k x t : ℝ) ≤
        (C*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ (tupleCollision t).primeFactors, (1+B/(p : ℝ)) := by
  let c : ℝ := 1/(160*(k : ℝ))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  let A := 4*smallSieveLoss k/c^k
  let B : ℝ := 3^k-1
  have hA : 0 < A := by
    have hh := smallSieveLoss_ge_one k
    dsimp [A]
    have : 0 < smallSieveLoss k := by linarith
    positivity
  have hB : 0 ≤ B := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  obtain ⟨X,hX⟩ := eventual_nat_sieve_scale k (by omega)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (selberg_error_le_main_scale k))
  have hpre : ∀ (x : ℕ), max X (max Y 2) ≤ x →
      ∀ t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1)),
        (tupleSievedCount k x t : ℝ) ≤
          ((A+1)*x/(Real.log (x : ℝ))^k)*tupleSieveLoss t := by
    intro x hx t
    have hxx : X ≤ x := (le_max_left _ _).trans hx
    have hxy : Y ≤ x := (le_max_left Y 2).trans ((le_max_right X _).trans hx)
    have hx2 : 2 ≤ x := (le_max_right Y 2).trans ((le_max_right X _).trans hx)
    obtain ⟨z,hz,hzs,he,hlog⟩ := hX x hxx
    let D := z^(4*k)
    let G := selbergG (goodTupleSieve hk t z) D
    let W := tupleSieveLoss t
    have hz0 : 1 ≤ z := by omega
    have hD : 1 ≤ D := one_le_pow₀ hz0
    have hG : 0 < G := selbergG_pos _ _ hD
    have hW : 1 ≤ W := tupleSieveLoss_ge_one t
    have hpow : c^k * Real.log (x : ℝ)^k ≤ Real.log (z : ℝ)^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hc.le (Real.log_natCast_nonneg _)) hlog _
    have hmain : Real.log (x : ℝ)^k ≤ A*W*(G/2) := by
      have hi := hpow.trans (goodTupleSieve_main_lower hk hz t)
      change c^k * Real.log (x : ℝ)^k ≤ (2*smallSieveLoss k)*W*G at hi
      have hcn : 0 < c^k := pow_pos hc _
      calc
        _ ≤ ((2*smallSieveLoss k)*W*G)/c^k := (le_div_iff₀ hcn).mpr (by rwa [mul_comm])
        _ = _ := by dsimp [A]; ring
    have herr : (D : ℝ)^10 ≤ (x : ℝ)/(Real.log (x : ℝ))^k := by
      have hy := hY x hxy
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (x : ℝ))] at hy
      norm_num at hy
      exact he.trans hy
    have hbound : (tupleSievedCount k x t : ℝ) ≤ (x : ℝ)/(G/2)+(D : ℝ)^10 := by
      apply (goodTupleSieve_bound hk t hzs hD).trans
      apply add_le_add _ le_rfl
      calc
        _ ≤ (2*(x : ℝ))/G := div_le_div_of_nonneg_right (by
          have hx2' : (2 : ℝ) ≤ x := by exact_mod_cast hx2
          push_cast
          linarith) hG.le
        _ = _ := by ring
    change _ ≤ ((A+1)*x/(Real.log (x : ℝ))^k)*W
    exact sieve_pointwise_from_estimates k (by exact_mod_cast hx2)
      (by positivity) hA hW hbound hmain herr
  obtain ⟨C,hC,h⟩ := pointwise_sieve_uniform_of_log_bound k (max X (max Y 2))
    (A := A+1) (B := B) (by linarith) hB hpre
  exact ⟨C,B,hC,hB,h⟩

/-- Erdős (1950), Theorem 2, checked without assuming the sieve estimate. -/
theorem theorem_2_complete (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ)^k)) ≤ C*x :=
  theorem_2_from_pointwise_sieve large_prime_tuple_sieve_checked k

end Erdos1950



open Erdos1950
open scoped BigOperators

theorem solution (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ) ^ k)) ≤ C * x :=
  theorem_2_complete k

#print axioms solution
