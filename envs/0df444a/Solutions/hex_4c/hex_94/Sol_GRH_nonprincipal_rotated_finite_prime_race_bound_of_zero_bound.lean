-- Prove2me | solution 1 for GRH.nonprincipal_rotated_finite_prime_race_bound_of_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:01:09.239322+00:00
-- url     : https://prove2.me/submissions/5ec06b81-39d3-4b15-9c68-2c82e128bca1

import Theorems.hex_9d.hex_8f.Thm_GRH_nonprincipal_complex_ramp_bound_above_five_eighths
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Theorems.hex_c9.hex_ff.Thm_GRH_finite_signed_prime_prefix_average_equals_ramp_difference
import Mathlib
open Finset ArithmeticFunction

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (β : ℝ)
    (hβ₀ : 5/8 < β) (hβ₁ : β < 1) (hz : ∀ z : ℂ, χ.LFunction z = 0 → z.re ≤ β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ k M : ℕ, 2 ≤ k → k ≤ M →
      |∑ p ∈ range (M+1) with p.Prime, Real.log p*(u*χ (p:ZMod q)).re*
        ((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)| ≤ D*(k:ℝ)^β := by
  obtain ⟨C,hC,hR⟩ := GRH.nonprincipal_complex_ramp_bound_above_five_eighths χ hn β hβ₀ hβ₁ hz
  obtain ⟨E,hE,hP⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  let B := C+E
  have hB : 0 ≤ B := add_nonneg hC hE
  refine ⟨2*B,by positivity,?_⟩
  intro u hu
  let b := fun i : ℕ => (u*χ (i:ZMod q)).re
  let ell := deriv χ.LFunction 1 / χ.LFunction 1
  let c := (u*ell).re
  let f := fun i : ℕ => (if i.Prime then Real.log i else 0)*b i
  let d := c + ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*b i/i
  let P := fun n : ℕ => (∑ i ∈ range (n+1), f i*max ((n:ℝ)/i-1) 0)+(n:ℝ)*d
  let V := fun k L : ℕ => (k:ℝ)*∑ n ∈ Ico k L, (∑ i ∈ range (n+1), f i)/((n:ℝ)*((n:ℝ)+1))
  let W := fun k M : ℕ => ∑ p ∈ range (M+1) with p.Prime,
      Real.log p*b p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)
  have hf : f 0 = 0 := by simp [f]
  have hb (i : ℕ) : |b i| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    simpa using mul_le_mul hu (χ.norm_le_one (i:ZMod q)) (norm_nonneg _) zero_le_one
  have h (k : ℕ) (hk : 2 ≤ k) : |P k| ≤ B*(k:ℝ)^β := by
    have hk1 : 1 ≤ k := by omega
    let Z := (∑ n ∈ range (k+1), (vonMangoldt n:ℂ)*χ (n:ZMod q)*
        (max ((k:ℝ)/n-1) 0:ℝ)) + (k:ℂ)*ell
    have zbound := hR (k:ℝ) (by exact_mod_cast (show 1 < k by omega))
    simp only [Nat.floor_natCast, Complex.ofReal_natCast] at zbound
    change ‖Z‖ ≤ C*(k:ℝ)^β at zbound
    have proj := (Complex.abs_re_le_norm (u*Z)).trans
      ((norm_mul u Z).le.trans ((mul_le_of_le_one_left (norm_nonneg Z) hu).trans zbound))
    have re_term (x y : ℝ) (z : ℂ) : (u*((x:ℂ)*z*(y:ℂ))).re = x*(u*z).re*y := by
      rw [show u*((x:ℂ)*z*(y:ℂ)) = (x:ℂ)*(u*z)*(y:ℂ) by ring]
      simp [Complex.mul_re]
    have lin : (u*((k:ℂ)*ell)).re = (k:ℝ)*c := by
      rw [show u*((k:ℂ)*ell) = (k:ℂ)*(u*ell) by ring]
      simp [Complex.mul_re,c]
    have eq : (u*Z).re = (∑ i ∈ range (k+1), vonMangoldt i*b i*max ((k:ℝ)/i-1) 0)+(k:ℝ)*c := by
      dsimp only [Z]
      rw [mul_add,Complex.add_re,mul_sum,Complex.re_sum,lin]
      simp only [re_term,b]
    rw [eq] at proj
    have comp := (hP b hb).2 k hk1 c
    have eqp : (∑ i ∈ range (k+1) with i.Prime, vonMangoldt i*b i*max ((k:ℝ)/i-1) 0) =
        ∑ i ∈ range (k+1), ((if i.Prime then Real.log i else 0)*b i)*max ((k:ℝ)/i-1) 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : i.Prime
      · simp [h,vonMangoldt_apply_prime h]
      · simp [h]
    rw [eqp] at comp
    have sq : Real.sqrt (k:ℝ) ≤ (k:ℝ)^β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith)
    let F := (∑ i ∈ range (k+1), vonMangoldt i*b i*max ((k:ℝ)/i-1) 0) + (k:ℝ)*c
    let P0 := (∑ i ∈ range (k+1), ((if i.Prime then Real.log i else 0)*b i)*max ((k:ℝ)/i-1) 0) +
        (k:ℝ)*(c + ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*b i/i)
    change |F| ≤ C*(k:ℝ)^β at proj
    change |F-P0| ≤ E*Real.sqrt (k:ℝ) at comp
    change |P0| ≤ (C+E)*(k:ℝ)^β
    calc
      |P0| = |F-(F-P0)| := by ring_nf
      _ ≤ |F|+|F-P0| := abs_sub _ _
      _ ≤ C*(k:ℝ)^β+E*(k:ℝ)^β :=
        add_le_add proj (comp.trans (mul_le_mul_of_nonneg_left sq hE))
      _ = _ := by ring
  have eqs (k M : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) :
      V k M = W k M ∧ P k + V k M = ((k:ℝ)/M)*P M := by
    have e := GRH.finite_signed_prime_prefix_average_equals_ramp_difference f hf d k M (by omega) hm
    refine ⟨e.1.trans ?_,e.2⟩
    dsimp only [W]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hp : i.Prime <;> simp [f,b,hp]
  have tail (k M : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) :
      |((k:ℝ)/M)*P M| ≤ B*(k:ℝ)*(M:ℝ)^(β-1) := by
    have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have a : 0 ≤ (k:ℝ)/M := by positivity
    rw [abs_mul,abs_of_nonneg a]
    calc
      _ ≤ ((k:ℝ)/M)*(B*(M:ℝ)^β) := mul_le_mul_of_nonneg_left (h M (hk.trans hm)) a
      _ = _ := by rw [Real.rpow_sub_one hM.ne']; ring
  have mono (k M L : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) (hl : M ≤ L) :
      B*(k:ℝ)*(L:ℝ)^(β-1) ≤ B*(k:ℝ)*(M:ℝ)^(β-1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < M by omega))
      (by exact_mod_cast hl) (by linarith)
  have point (k L : ℕ) (hk : 2 ≤ k) (hl : k ≤ L) : |V k L| ≤ (2*B)*(k:ℝ)^β := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have e := (eqs k L hk hl).2
    have t := (tail k L hk hl).trans (mono k k L hk le_rfl hl)
    have s : B*(k:ℝ)*(k:ℝ)^(β-1) = B*(k:ℝ)^β := by
      rw [Real.rpow_sub_one hk'.ne']; field_simp
    rw [s] at t
    calc
      |V k L| = |((k:ℝ)/L)*P L-P k| := by rw [←e]; congr 1; ring
      _ ≤ |((k:ℝ)/L)*P L|+|P k| := abs_sub _ _
      _ ≤ B*(k:ℝ)^β+B*(k:ℝ)^β := add_le_add t (h k hk)
      _ = _ := by ring
  intro k M hk hm
  change |W k M| ≤ (2*B)*(k:ℝ)^β
  rw [← (eqs k M hk hm).1]
  exact point k M hk hm
