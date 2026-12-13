-- Prove2me | solution 1 for ABC.erdos_woods_finitely_many_exceptions
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:28:25.077415+00:00
-- url     : https://prove2.me/submissions/74a3efae-114c-4f41-b0dd-f39cec26d59b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_07.hex_79.Thm_abc_conjecture_strong

open scoped BigOperators

namespace ABCErdosWoods

/-- Squarefree kernel as a product over the prime factors (ℕ-valued radical). -/
noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad_eq_radical (n : ℕ) : rad n = UniqueFactorizationMonoid.radical n :=
  Nat.radical_eq_prod_primeFactors.symm

theorem ew_finite (k : ℕ) (hk : 1 ≤ k) (d : ℕ) (hd : 1 ≤ d) :
    {a : ℕ | 1 ≤ a ∧ ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p →
      (p ∣ a + i ↔ p ∣ a + d + i)}.Finite := by
  classical
  obtain ⟨K, hKpos, hK⟩ := abc_conjecture_strong (1 / 2 : ℝ) (by norm_num)
  refine Set.Finite.subset (Set.finite_Iic (Nat.ceil (K * (d : ℝ) ^ ((5 : ℝ) / 2)))) ?_
  intro a ha
  obtain ⟨ha1, hcond⟩ := ha
  have hk0 : 0 < k := hk
  -- the condition at i = 0: same set of prime divisors for a and a + d
  have hcond0 : ∀ p : ℕ, Nat.Prime p → (p ∣ a ↔ p ∣ a + d) := by
    intro p hp
    have h := hcond ⟨0, hk0⟩ p hp
    simpa using h
  have hpf : a.primeFactors = (a + d).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨hp, (hcond0 p hp).1 hdvd, by omega⟩
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨hp, (hcond0 p hp).2 hdvd, by omega⟩
  -- split a and d by their gcd
  set g : ℕ := Nat.gcd a d with hgdef
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
  have hga : g ∣ a := Nat.gcd_dvd_left a d
  have hgd : g ∣ d := Nat.gcd_dvd_right a d
  set x : ℕ := a / g with hxdef
  set y : ℕ := d / g with hydef
  have hx : g * x = a := by
    rw [hxdef, Nat.mul_comm]
    exact Nat.div_mul_cancel hga
  have hy : g * y = d := by
    rw [hydef, Nat.mul_comm]
    exact Nat.div_mul_cancel hgd
  have hxpos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, Nat.mul_zero] at hx
      omega
    · exact h
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, Nat.mul_zero] at hy
      omega
    · exact h
  have hcxy : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hgpos
  have hcyz : Nat.Coprime y (x + y) := Nat.coprime_add_self_right.2 hcxy.symm
  have hcxz : Nat.Coprime x (x + y) := by
    rw [Nat.add_comm x y]
    exact Nat.coprime_add_self_right.2 hcxy
  -- abc on the coprime triple (x, y, x+y)
  have habc := hK x y (x + y) hxpos hypos (by omega) hcxy hcyz hcxz rfl
  -- every prime of x*y*(x+y) divides d
  have hsub : (x * y * (x + y)).primeFactors ⊆ d.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpdvd, -⟩ := hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by omega⟩
    have h1 : p ∣ x ∨ p ∣ y ∨ p ∣ (x + y) := by
      rcases hpp.dvd_mul.mp hpdvd with h | h
      · rcases hpp.dvd_mul.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h)
    have hxa : x ∣ a := ⟨g, by rw [Nat.mul_comm, hx]⟩
    have hyd : y ∣ d := ⟨g, by rw [Nat.mul_comm, hy]⟩
    have hgz : g * (x + y) = a + d := by
      rw [Nat.mul_add, hx, hy]
    rcases h1 with h | h | h
    · have hpa : p ∣ a := h.trans hxa
      have hh := Nat.dvd_sub ((hcond0 p hpp).1 hpa) hpa
      simpa using hh
    · exact h.trans hyd
    · have hpd : p ∣ a + d := by
        rw [← hgz]
        exact dvd_mul_of_dvd_right h g
      have hpa : p ∣ a := (hcond0 p hpp).2 hpd
      have hh := Nat.dvd_sub hpd hpa
      simpa using hh
  have hprod_le : (∏ p ∈ (x * y * (x + y)).primeFactors, (p : ℝ)) ≤ (rad d : ℝ) := by
    have h1 : (∏ p ∈ (x * y * (x + y)).primeFactors, (p : ℝ)) ≤
        ∏ p ∈ d.primeFactors, (p : ℝ) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => (p : ℝ)) hsub ?_ ?_
      · intro p _
        positivity
      · intro p hp _
        have := (Nat.mem_primeFactors.mp hp).1.one_lt
        exact_mod_cast this.le
    have h2 : ((rad d : ℕ) : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      unfold rad
      push_cast
      rfl
    rw [h2]
    exact h1
  have hz_bound : (((x + y : ℕ)) : ℝ) < K * ((rad d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
    have hpow : (∏ p ∈ (x * y * (x + y)).primeFactors, (p : ℝ)) ^ (1 + 1 / 2 : ℝ) ≤
        ((rad d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      have h32 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
      rw [h32]
      exact Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
    calc (((x + y : ℕ)) : ℝ)
        < K * (∏ p ∈ (x * y * (x + y)).primeFactors, (p : ℝ)) ^ (1 + 1 / 2 : ℝ) := habc
      _ ≤ K * ((rad d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow hKpos.le
  -- rad d ≤ d
  have hdne : d ≠ 0 := by omega
  have hrad_dvd : rad d ∣ d := by
    rw [rad_eq_radical]
    exact (Nat.radical_dvd_iff hdne).2 (fun _ hp => hp)
  have hrad_le : rad d ≤ d := Nat.le_of_dvd (by omega) hrad_dvd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hz_lt : (((x + y : ℕ)) : ℝ) < K * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : ((rad d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrad_le
    calc (((x + y : ℕ)) : ℝ) < K * ((rad d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := hz_bound
      _ ≤ K * (d : ℝ) ^ ((3 : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hKpos.le
          exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have ha_lt : (a : ℝ) < K * (d : ℝ) ^ ((5 : ℝ) / 2) := by
    have hg_le : (g : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hgd
    have hxz : (x : ℝ) ≤ ((x + y : ℕ) : ℝ) := by
      push_cast
      linarith
    have hga_r : (g : ℝ) * (x : ℝ) = (a : ℝ) := by
      have h := hx
      exact_mod_cast h
    calc (a : ℝ) = (g : ℝ) * (x : ℝ) := hga_r.symm
      _ ≤ (g : ℝ) * ((x + y : ℕ) : ℝ) := by gcongr
      _ ≤ (d : ℝ) * ((x + y : ℕ) : ℝ) := by gcongr
      _ < (d : ℝ) * (K * (d : ℝ) ^ ((3 : ℝ) / 2)) := by
          exact mul_lt_mul_of_pos_left hz_lt hdpos
      _ = K * (d : ℝ) ^ ((5 : ℝ) / 2) := by
          have h5 : (5 : ℝ) / 2 = 1 + 3 / 2 := by norm_num
          rw [h5, Real.rpow_add hdpos, Real.rpow_one]
          ring
  have hbox : a ≤ Nat.ceil (K * (d : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h1 : (a : ℝ) ≤ ((Nat.ceil (K * (d : ℝ) ^ ((5 : ℝ) / 2)) : ℕ) : ℝ) :=
      le_trans ha_lt.le (Nat.le_ceil _)
    exact_mod_cast h1
  exact hbox

end ABCErdosWoods

open ABCErdosWoods

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∀ d : ℕ, 1 ≤ d →
      {a : ℕ | 1 ≤ a ∧ ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p →
        (p ∣ a + i ↔ p ∣ a + d + i)}.Finite := by
  intro d hd
  exact ew_finite k hk d hd
