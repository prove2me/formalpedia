-- Prove2me | solution 1 for GRH.prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:37:51.901663+00:00
-- url     : https://prove2.me/submissions/ab7e76ab-36f7-46df-835a-4b993463bece

import Theorems.hex_24.hex_94.Thm_GRH_nonprincipal_reciprocal_prime_boundary_stretched_exponential
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable abbrev mass (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i
private noncomputable abbrev reciprocalPrefix (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i/i
private noncomputable abbrev w (n : ℕ) : ℝ := 1/(n:ℝ)-1/((n:ℝ)+1)

private lemma abel (a : ℕ → ℝ) (k M : ℕ) (h : k ≤ M) :
    reciprocalPrefix a M - reciprocalPrefix a k = mass a M/(M:ℝ) - mass a k/(k:ℝ) + ∑ i ∈ Ico k M, mass a i*w i := by
  induction M,h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have A : mass a (m+1) = mass a m + a (m+1) := sum_range_succ _ _
    have S : reciprocalPrefix a (m+1) = reciprocalPrefix a m + a (m+1)/((m+1:ℕ):ℝ) := sum_range_succ _ _
    rw [A,S,sum_Ico_succ_top hm]
    dsimp only [w] at ih ⊢
    push_cast;linear_combination ih

private noncomputable abbrev avg (f : ℕ → ℝ) (k M : ℕ) : ℝ :=
  (k:ℝ)*∑ i ∈ Ico k M, mass f i/((i:ℝ)*((i:ℝ)+1))

private lemma cutoff_decay (a : ℝ) (ha : 0<a) :
    ∀ᶠ k : ℕ in atTop,
      let M := k^((Nat.log 2 k+1)^2)
      Real.exp (-a*Real.sqrt (Real.log M)) ≤ ((k:ℝ)^2)⁻¹ := by
  have log_event := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((2/a)^2)
  filter_upwards [log_event,eventually_ge_atTop 2] with k hlog hk
  let l := Nat.log 2 k+1
  let M := k^(l^2)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have log0 : 0≤Real.log k := Real.log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hkpow : k ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
  have bl : Real.log k ≤ (l:ℝ) := by
    have le' : (k:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast hkpow
    calc _ ≤ Real.log ((2:ℝ)^l) := Real.log_le_log hk0 le'
         _ = (l:ℝ)*Real.log 2 := Real.log_pow ..
         _ ≤ _ := mul_le_of_le_one_right hl0 (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have root : Real.sqrt (Real.log M) = (l:ℝ)*Real.sqrt (Real.log k) := by
    simp only [M,Nat.cast_pow,Real.log_pow]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl0]
  have big := (Real.le_sqrt (by positivity : (0:ℝ)≤2/a) log0).mpr hlog
  have coeff : 2 ≤ a*Real.sqrt (Real.log k) := by linarith only [(div_le_iff₀ ha).mp big]
  change Real.exp (-a*Real.sqrt (Real.log M)) ≤ _
  calc _ ≤ Real.exp (-(2*Real.log k)) := by
          rw [root]; apply Real.exp_le_exp.mpr
          nlinarith only [bl,mul_le_mul_of_nonneg_left coeff hl0]
       _ = ((k:ℝ)^2)⁻¹ := by
          rw [Real.exp_neg,show 2*Real.log (k:ℝ)=Real.log ((k:ℝ)^2) by rw [Real.log_pow];norm_num,
            Real.exp_log (by positivity)]

set_option maxHeartbeats 900000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let f := fun n : ℕ => (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
    let A := fun n : ℕ => ∑ i ∈ range (n+1), f i
    let V := fun k M : ℕ => (k:ℝ)*∑ n ∈ Ico k M, A n/((n:ℝ)*((n:ℝ)+1))
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
    let P := fun k : ℕ => (∑ n ∈ range (k+1) with n.Prime,
      Real.log n*(χ (n:ZMod q)).re*max ((k:ℝ)/n-1) 0)+(k:ℝ)*d
    ∃ a E : ℝ, 0<a ∧ 0≤E ∧
      (∀ᶠ k : ℕ in atTop, ∀ M : ℕ, k ≤ M → |P k+V k M| ≤
        E*(k:ℝ)*Real.exp (-a*Real.sqrt (Real.log M))) ∧
      (∀ᶠ k : ℕ in atTop, let M := k^((Nat.log 2 k+1)^2); |P k+V k M| ≤ E/(k:ℝ)) := by
  let f (n : ℕ) := (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
  let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
    ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
  let P (k : ℕ) := (∑ n ∈ range (k+1) with n.Prime,
      Real.log n*(χ (n:ZMod q)).re*max ((k:ℝ)/n-1) 0)+(k:ℝ)*d
  obtain ⟨a,E,ha,hE,hr⟩ := GRH.nonprincipal_reciprocal_prime_boundary_stretched_exponential q χ hχ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hr
  have finite (k M : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
      P k + avg f k M = (k:ℝ)*(reciprocalPrefix f M+d-mass f M/(M:ℝ)) := by
    have kn : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have pk : P k = (k:ℝ)*(reciprocalPrefix f k+d)-mass f k := by
      have sum_id : (∑ n ∈ range (k+1) with n.Prime, Real.log n*(χ (n:ZMod q)).re*max ((k:ℝ)/n-1) 0) =
          (k:ℝ)*reciprocalPrefix f k - mass f k := by
        dsimp only [reciprocalPrefix,mass];rw [sum_filter,mul_sum,←sum_sub_distrib]
        apply sum_congr rfl;intro n hn
        by_cases hp : n.Prime
        · have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hp.pos
          have hnle : 1 ≤ (k:ℝ)/n := (one_le_div hn0).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn))
          simp only [f,hp,if_true,max_eq_left (sub_nonneg.mpr hnle)]
          ring
        · simp [f,hp]
      dsimp only [P];rw [sum_id];ring
    have terms : avg f k M = (k:ℝ)*∑ n ∈ Ico k M, mass f n*w n := by
      dsimp only [avg];congr 1;apply sum_congr rfl;intro n hn
      have hn0 : (0:ℝ)<n := kn.trans_le (by exact_mod_cast (mem_Ico.mp hn).1)
      dsimp only [w];field_simp <;> ring
    have eq := congrArg (fun x : ℝ => (k:ℝ)*x) (abel f k M hkM)
    have cancel : (k:ℝ)*(mass f k/(k:ℝ))=mass f k := by field_simp
    rw [pk,terms]
    linear_combination -eq + cancel
  have bound : ∀ᶠ k : ℕ in atTop, ∀ M : ℕ, k ≤ M → |P k+avg f k M| ≤ E*(k:ℝ)*Real.exp (-a*Real.sqrt (Real.log M)) := by
    filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 1] with k hJk hk M hM
    have h := hJ M (hJk.trans hM)
    change |reciprocalPrefix f M+d|+|mass f M|/(M:ℝ) ≤ _ at h
    have hs := abs_sub (reciprocalPrefix f M+d) (mass f M/(M:ℝ))
    have absNat (n : ℕ) : |(n:ℝ)| = (n:ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_div,absNat M] at hs
    rw [finite k M hk hM,abs_mul,absNat k]
    calc _ ≤ (k:ℝ)*(E*Real.exp (-a*Real.sqrt (Real.log M))) := mul_le_mul_of_nonneg_left (hs.trans h) (Nat.cast_nonneg _)
         _ = _ := by ring
  refine ⟨a,E,ha,hE,bound,?_⟩
  filter_upwards [bound,cutoff_decay a ha,eventually_ge_atTop 1] with k b hk hk1
  let M := k^((Nat.log 2 k+1)^2)
  have hM : k ≤ M := Nat.le_self_pow (by positivity) _
  have kn : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  change |P k+avg f k M| ≤ _
  calc _ ≤ E*(k:ℝ)*Real.exp (-a*Real.sqrt (Real.log M)) := b M hM
       _ ≤ E*(k:ℝ)*((k:ℝ)^2)⁻¹ := mul_le_mul_of_nonneg_left hk (by positivity)
       _ = E/(k:ℝ) := by field_simp
