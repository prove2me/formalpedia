-- Prove2me | solution 1 for GRH.damped_prime_mass_two_interval_prefix_bounds
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:39:06.910061+00:00
-- url     : https://prove2.me/submissions/0e3454e5-f8af-4255-a229-dd5004612887

import Theorems.hex_69.hex_18.Thm_GRH_prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff
import Theorems.hex_c4.hex_a7.Thm_GRH_nonprincipal_damped_prime_mass_tracks_corrected_ramp
import Theorems.hex_67.hex_6d.Thm_GRH_damped_prime_mass_has_uniform_finite_cutoff
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable abbrev stepWeight (n : ℕ) : ℝ := 1/((n:ℝ)*((n:ℝ)+1))
private lemma total_weight (k M : ℕ) (hk : 1 ≤ k) (hM : k ≤ M) :
    ∑ n ∈ Ico k M, stepWeight n = 1/(k:ℝ)-1/(M:ℝ) := by
  induction M,hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [sum_Ico_succ_top hm,ih]
    dsimp only [stepWeight];push_cast;field_simp <;> ring

private lemma block_bounds (A : ℕ → ℝ) (k M : ℕ) (hk : 1 ≤ k) (hM : k ≤ M)
    (l u : ℝ) (h : ∀ n ∈ Ico k M, l ≤ A n ∧ A n ≤ u) :
    l*(1/(k:ℝ)-1/(M:ℝ)) ≤ ∑ n ∈ Ico k M, A n*stepWeight n ∧
    (∑ n ∈ Ico k M, A n*stepWeight n) ≤ u*(1/(k:ℝ)-1/(M:ℝ)) := by
  rw [←total_weight k M hk hM,mul_sum,mul_sum]
  constructor
  · exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (h n hn).1 (by dsimp [stepWeight];positivity)
  · exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (h n hn).2 (by dsimp [stepWeight];positivity)

set_option maxHeartbeats 500000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let A := fun n : ℕ => ∑ i ∈ range (n+1),
      (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      let M := k^((Nat.log 2 k+1)^2)
      let u := ((k:ℝ)^2)⁻¹
      let S := ∑ n ∈ range (k^(12*k^2)+1), (if n.Prime then Real.log n else 0)*
        (χ (n:ZMod q)).re*(n:ℝ)^(-u)/n*(min n k : ℕ)
      ∀ H : ℕ, k ≤ H → H ≤ M → ∀ l u₁ r u₂ : ℝ,
        (∀ n ∈ Ico k H, l ≤ A n ∧ A n ≤ u₁) →
        (∀ n ∈ Ico H M, r ≤ A n ∧ A n ≤ u₂) →
        let w₁ := 1 - (k:ℝ)/H
        let w₂ := (k:ℝ)/H - (k:ℝ)/M
        l*w₁+r*w₂-B*Real.sqrt k ≤ S ∧ S ≤ u₁*w₁+u₂*w₂+B*Real.sqrt k := by
  obtain ⟨a,E,ha,hE,_,hav⟩ := GRH.prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff q χ hχ
  obtain ⟨D,hD,htrack⟩ := GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp q χ hχ
  let b (n : ℕ) := (χ (n:ZMod q)).re
  let A (n : ℕ) := ∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*b i
  refine ⟨E+D+4,by positivity,?_⟩
  filter_upwards [hav,htrack,eventually_ge_atTop 2] with k av ht hk
  dsimp only
  intro H h1 h2 l u₁ r u₂ left right
  let M := k^((Nat.log 2 k+1)^2)
  let N := k^(12*k^2)
  let u := ((k:ℝ)^2)⁻¹
  let t (n : ℕ) := (if n.Prime then Real.log n else 0)*b n*(n:ℝ)^(-u)/n*(min n k : ℕ)
  let S := ∑ n ∈ range (N+1), t n
  let V := (k:ℝ) * ∑ n ∈ Ico k M, A n*stepWeight n
  let P := (∑ p ∈ range (k+1) with p.Prime, Real.log p*b p*max ((k:ℝ)/p-1) 0)+(k:ℝ)*
    ((deriv χ.LFunction 1/χ.LFunction 1).re+∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*b n/n)
  have hb (n : ℕ) : |b n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have ft := (GRH.damped_prime_mass_has_uniform_finite_cutoff k hk b hb).2.2
  change |(∑' n : ℕ,t n)-S| ≤ 4/(k:ℝ) at ft
  have tr : |P + ∑' n : ℕ,t n| ≤ D*Real.sqrt k := ht.2
  have av' : |P+V| ≤ E/(k:ℝ) := by simpa only [V,A,stepWeight,mul_one_div] using av
  have kn : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  have sk : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt kn
  have err (X : ℝ) (hX : 0 ≤ X) : X/(k:ℝ) ≤ X*Real.sqrt k :=
    (div_le_self hX kn).trans (le_mul_of_one_le_right hX sk)
  have close : |S-V| ≤ (E+D+4)*Real.sqrt k := by
    rw [abs_le] at av' tr ft ⊢
    constructor <;> linarith only [av'.1,av'.2,tr.1,tr.2,ft.1,ft.2,err E hE,err 4 (by norm_num)]
  have hL := block_bounds A k H (by omega) h1 l u₁ left
  have hR := block_bounds A H M (by omega) h2 r u₂ right
  have split : V = (k:ℝ)*((∑ n ∈ Ico k H,A n*stepWeight n)+(∑ n ∈ Ico H M,A n*stepWeight n)) := by
    rw [sum_Ico_consecutive _ h1 h2]
  have lk : (k:ℝ)*(1/(k:ℝ))=1 := by field_simp
  have combine (x y : ℝ) :
      (k:ℝ)*(x*(1/(k:ℝ)-1/(H:ℝ))+y*(1/(H:ℝ)-1/(M:ℝ))) =
      x*(1-(k:ℝ)/H)+y*((k:ℝ)/H-(k:ℝ)/M) := by
    linear_combination x*lk
  have lo := mul_le_mul_of_nonneg_left (add_le_add hL.1 hR.1) kp.le
  have hi := mul_le_mul_of_nonneg_left (add_le_add hL.2 hR.2) kp.le
  rw [combine,←split] at lo
  rw [combine,←split] at hi
  change _ ≤ S ∧ S ≤ _
  exact ⟨by linarith only [lo,(abs_le.mp close).1],by linarith only [hi,(abs_le.mp close).2]⟩
