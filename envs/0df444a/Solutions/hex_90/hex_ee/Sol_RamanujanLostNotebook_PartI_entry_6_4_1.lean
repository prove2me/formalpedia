-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:12:57.637538+00:00
-- url     : https://prove2.me/submissions/4b484a05-886a-4b9b-9aa9-274c5a2cc2b0

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Theorems.hex_84.hex_01.Thm_RamanujanLostNotebook_PartI_lemma_6_2_1_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_48.hex_a3.Thm_RamanujanLostNotebook_PartI_lemma_6_2_1_ii
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_ad.hex_1c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_1_iii
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_23.hex_a7.Thm_RamanujanLostNotebook_PartI_lemma_6_4_1_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_df.hex_72.Thm_RamanujanLostNotebook_PartI_lemma_6_4_2_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_ff.hex_02.Def_RNotes_P2M_PartI_theorem_6_4_1_aux
import Definitions.hex_af.hex_ee.Def_RNotes_P2M_PartI_entry_6_4_1_aux
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_4_1`

Title: Third G-ratio representation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.1, p. 161, eq. (6.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators
theorem solution (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G a b l q ≠ 0) (hreg : ch6RegularCF (fun n => l * q ^ n - a * b * q ^ (2 * n)) (fun n => if n = 0 then 1 + a * q else 1 + q ^ n * (a * q + b))) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term (a * q) b (l * q) q) ∧
    ch6HasCF true 1 (fun n => l * q ^ n - a * b * q ^ (2 * n)) (fun n => if n = 0 then 1 + a * q else 1 + q ^ n * (a * q + b)) (ch6G (a * q) b (l * q) q / ch6G a b l q) := by
  refine ⟨(lemma_6_4_1_i a b l q hq hb).1, (lemma_6_4_1_i (a*q) b (l*q) q hq (by
    intro k
    rw [show b * q^(k+1) = b * q^(k+1) by rfl]
    exact hb k)).1, ?_⟩
  let u : ℕ → ℂ := fun n => l * q^n - a * b * q^(2*n)
  let d : ℕ → ℂ := fun n => if n = 0 then 1 + a * q else 1 + q^n * (a * q + b)
  let T : ℕ → ℂ := fun n => ch6P (a * q^n) (b * q^(n-1)) (l * q^n) q
  have hT0 : T 0 = ch6P a b l q := by simp [T]
  have hTsucc : ∀ n, T (n+1) = ch6P (a * q^(n+1)) (b * q^n) (l * q^(n+1)) q := by
    intro n
    simp [T]
  have hrec : ∀ n, T n = d n * T (n+1) + u (n+1) * T (n+2) := by
    intro n
    cases n with
    | zero =>
      show T 0 = d 0 * T 1 + u 1 * T 2
      have hT1 : T 1 = ch6P (a*q) b (l*q) q := by simp [T]
      have hT2 : T 2 = ch6P (a*q^2) (b*q) (l*q^2) q := by simp [T]
      have hd0 : d 0 = 1 + a*q := by simp [d]
      have hu1 : u 1 = l*q^1 - a*b*q^(2*1) := rfl
      rw [hT0, hT1, hT2, hd0, hu1]
      have hbq : ∀ k : ℕ, 1 + (b*q) * q^(k+1) ≠ 0 := by
        intro k
        have h := hb (k+1)
        rwa [show b*q^(k+1+1) = (b*q)*q^(k+1) by ring] at h
      have h1 := (lemma_6_4_1_i a b l q hq hb).2
      have h3 := (lemma_6_2_1_iii (a*q) b (l*q) q hq hb).2
      have h5 := (lemma_6_2_1_i (a*q) (b*q) (l*q^2) q hq hbq).2
      have h7 := (lemma_6_2_1_ii (a*q) (b*q) (l*q) q hq hbq).2
      have e1 : a*q*q = a*q^2 := by ring
      have e2 : b*q*q = b*q^2 := by ring
      have e3 : l*q*q = l*q^2 := by ring
      have e4 : l*q^2*q = l*q^3 := by ring
      have e5 : l*q*q^2 = l*q^3 := by ring
      rw [e1, e3] at h3
      rw [e1, e2, e4] at h5
      rw [e1, e2, e3, e5] at h7
      linear_combination h1 - a*q*h3 - a*q*h7 + l*q*h5
    | succ m =>
      show T (m+1) = d (m+1) * T (m+1+1) + u (m+1+1) * T (m+2+1)
      have hd : d (m+1) = 1 + q^(m+1)*(a*q+b) := by simp [d]
      have hu : u (m+1+1) = l*q^(m+1+1) - a*b*q^(2*(m+1+1)) := rfl
      rw [hTsucc m, hTsucc (m+1), hTsucc (m+2), hd, hu]
      have hb' : ∀ k : ℕ, 1 + (b*q^m) * q^(k+1) ≠ 0 := by
        intro k
        have h := hb (m+k)
        have he : (b*q^m)*q^(k+1) = b*q^(m+k+1) := by ring
        rwa [he]
      have h1 := (lemma_6_2_1_iii (a*q^(m+1)) (b*q^m) (l*q^(m+1)) q hq hb').2
      have h2 := (lemma_6_4_2_i (a*q^(m+1)) (b*q^m) (l*q^(m+1)) q hq hb').2
      have hp1 : a*q^(m+1)*q = a*q^(m+1+1) := by ring
      have hp2 : b*q^m*q = b*q^(m+1) := by ring
      have hp3 : l*q^(m+1)*q = l*q^(m+1+1) := by ring
      have hp4 : a*q^(m+1)*q^2 = a*q^(m+2+1) := by ring
      have hp5 : b*q^m*q^2 = b*q^(m+2) := by ring
      have hp6 : l*q^(m+1)*q^2 = l*q^(m+2+1) := by ring
      rw [hp1, hp2, hp3] at h1
      rw [hp1, hp2, hp3, hp4, hp5, hp6] at h2
      linear_combination h1 + h2
  have hTlim : Tendsto T atTop (𝓝 1) := by
    exact e641_tail_limit a b l q hq hb
  have hsumcoef : Summable (fun n : ℕ => ‖d (n+1) - 1‖ + ‖u (n+1)‖) := by
    have hgeom : Summable (fun n : ℕ => (‖a‖ * ‖q‖ + ‖b‖ + ‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1)) := by
      have h := summable_geometric_of_lt_one (norm_nonneg q) hq
      have h1 : Summable (fun n : ℕ => ‖q‖^(n+1)) := (summable_nat_add_iff 1).mpr h
      exact h1.mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hd : d (n+1) = 1 + q^(n+1)*(a*q+b) := by
      dsimp [d]
    have hu : u (n+1) = l*q^(n+1) - a*b*q^(2*(n+1)) := by
      dsimp [u]
    rw [hd, hu]
    have h1 : 1 + q^(n+1)*(a*q+b) - 1 = q^(n+1)*(a*q+b) := by ring
    rw [h1]
    have hb1 : ‖q^(n+1)*(a*q+b)‖ ≤ (‖a‖ * ‖q‖ + ‖b‖) * ‖q‖^(n+1) := by
      calc
        ‖q^(n+1)*(a*q+b)‖ = ‖q‖^(n+1) * ‖a*q+b‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖q‖^(n+1) * (‖a‖ * ‖q‖ + ‖b‖) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg q) _)
          calc ‖a*q+b‖ ≤ ‖a*q‖ + ‖b‖ := norm_add_le _ _
            _ = ‖a‖ * ‖q‖ + ‖b‖ := by rw [norm_mul]
        _ = (‖a‖ * ‖q‖ + ‖b‖) * ‖q‖^(n+1) := by ring
    have hb2 : ‖l*q^(n+1) - a*b*q^(2*(n+1))‖ ≤ (‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1) := by
      calc
        ‖l*q^(n+1) - a*b*q^(2*(n+1))‖ ≤ ‖l*q^(n+1)‖ + ‖a*b*q^(2*(n+1))‖ := norm_sub_le _ _
        _ = ‖l‖ * ‖q‖^(n+1) + ‖a‖ * ‖b‖ * ‖q‖^(2*(n+1)) := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ (‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1) := by
          have hqle : ‖q‖^(2*(n+1)) ≤ ‖q‖^(n+1) := by
            apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
            omega
          have h1 : ‖a‖ * ‖b‖ * ‖q‖^(2*(n+1)) ≤ ‖a‖ * ‖b‖ * ‖q‖^(n+1) :=
            mul_le_mul_of_nonneg_left hqle (by positivity)
          nlinarith [norm_nonneg l, norm_nonneg a, norm_nonneg b, pow_nonneg (norm_nonneg q) (n+1)]
        _ = (‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1) := by ring
    calc
      ‖q^(n+1)*(a*q+b)‖ + ‖l*q^(n+1) - a*b*q^(2*(n+1))‖
          ≤ (‖a‖ * ‖q‖ + ‖b‖) * ‖q‖^(n+1) + (‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1) :=
            add_le_add hb1 hb2
      _ = (‖a‖ * ‖q‖ + ‖b‖ + ‖l‖ + ‖a‖ * ‖b‖) * ‖q‖^(n+1) := by ring
  have hA : Tendsto (fun n : ℕ => (ch6Continuants u d n).1.2) atTop (𝓝 (T 0)) := by
    have h := ch6_component_limit u d (fun n => (ch6Continuants u d n).1.2)
      (fun n => (ch6Continuants u d n).1.1) T 0 1 (T 0)
      (by norm_num) (by norm_num) hTlim
      (fun n => by simp [ch6Continuants])
      (fun n => by simp [ch6Continuants])
      (fun n => (ch6_continuant_invariant u d T hrec n).1)
      (by simpa using hsumcoef)
    simpa using h
  have hB : Tendsto (fun n : ℕ => (ch6Continuants u d n).2.2) atTop (𝓝 (T 1)) := by
    have h := ch6_component_limit u d (fun n => (ch6Continuants u d n).2.2)
      (fun n => (ch6Continuants u d n).2.1) T 0 1 (T 1)
      (by norm_num) (by norm_num) hTlim
      (fun n => by simp [ch6Continuants])
      (fun n => by simp [ch6Continuants])
      (fun n => (ch6_continuant_invariant u d T hrec n).2)
      (by simpa using hsumcoef)
    simpa using h
  have hU : qPochInf (-b*q) q ≠ 0 := by
    unfold qPochInf
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : (1:ℂ) - (-b*q)*q^j = 1 + b*q^(j+1) := by ring
    rw [hpow]
    exact hb j
  have hT0ne : T 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hU hG
  have hden : T 0 ≠ 0 := hT0ne
  have hlim := hB.div hA hden
  have hratio : T 1 / T 0 = ch6G (a*q) b (l*q) q / ch6G a b l q := by
    have hT1 : T 1 = qPochInf (-b*q) q * ch6G (a*q) b (l*q) q := by
      rw [hTsucc 0]
      dsimp [ch6P]
      simp
    have hT0' : T 0 = qPochInf (-b*q) q * ch6G a b l q := by
      rw [hT0]
      rfl
    rw [hT1, hT0']
    exact mul_div_mul_left _ _ hU
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true, one_mul]
  exact ⟨hA.eventually_ne hden, hlim⟩
