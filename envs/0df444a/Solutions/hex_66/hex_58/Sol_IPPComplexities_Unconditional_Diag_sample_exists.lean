-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.sample_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:18.012498+00:00
-- url     : https://prove2.me/submissions/60fa9e48-0187-49e0-a27c-6356c4e16241

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode
namespace IPPComplexities.Unconditional.Diag
namespace Sample
open Finset
theorem sum_prod_pow {α : Type} [Fintype α] (k : ℕ) (g : α → ℝ) :
    ∑ T : Fin k → α, ∏ j, g (T j) = (∑ a, g a) ^ k := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => g a)]
  simp
theorem prod_ite_pow {k : ℕ} (P : Fin k → Prop) [DecidablePred P] (z : ℝ) :
    ∏ j, (if P j then z else 1) = z ^ (univ.filter P).card := by
  rw [Finset.prod_ite]; simp
theorem mgf {α : Type} [Fintype α] (p : α → ℝ) (k : ℕ) (h : α → Bool) (z : ℝ) :
    ∑ T : Fin k → α, (∏ j, p (T j)) * z ^ (univ.filter (fun j => h (T j) = true)).card =
      (∑ a, p a * (if h a = true then z else 1)) ^ k := by
  rw [← sum_prod_pow]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [← prod_ite_pow (fun j => h (T j) = true), ← Finset.prod_mul_distrib]
theorem markov {β : Type} [Fintype β] (B : β → Prop) [DecidablePred B] (w φ : β → ℝ)
    (hw : ∀ T, 0 ≤ w T) (hφ : ∀ T, 0 ≤ φ T) (hB : ∀ T, B T → 1 ≤ φ T) :
    ∑ T, (if B T then w T else 0) ≤ ∑ T, w T * φ T := by
  refine Finset.sum_le_sum (fun T _ => ?_)
  split_ifs with h
  · nlinarith [hw T, hB T h]
  · exact mul_nonneg (hw T) (hφ T)
end Sample
open Finset Sample in
theorem _root_.solution {α E : Type} [Fintype α] [Fintype E] (μ : PMF α) (f : E → α → Bool)
    (lower upper : E → Prop) (K k : ℕ) (hK : 1 ≤ K) (hE : Fintype.card E ≤ 2 ^ K) (hk : 256 * K ≤ k)
    (hl : ∀ e, lower e → (2 : ℝ) / 3 ≤ ∑ a, (μ a).toReal * (if f e a then 1 else 0))
    (hu : ∀ e, upper e → ∑ a, (μ a).toReal * (if f e a then 1 else 0) ≤ 1 / 3) :
    ∃ T : Fin k → α, ∀ e,
      (lower e → k ≤ 2 * (Finset.univ.filter (fun j => f e (T j) = true)).card) ∧
      (upper e → 2 * (Finset.univ.filter (fun j => f e (T j) = true)).card < k) := by
  classical
  set p : α → ℝ := fun a => (μ a).toReal with hpdef
  have hp0 : ∀ a, 0 ≤ p a := fun a => ENNReal.toReal_nonneg
  have hp1 : ∑ a, p a = 1 := by
    simp only [hpdef]
    have hs : ∑ a, μ a = 1 := by
      have := μ.tsum_coe
      rwa [tsum_fintype] at this
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a), hs]
    simp
  set w : (Fin k → α) → ℝ := fun T => ∏ j, p (T j) with hwdef
  have hw0 : ∀ T, 0 ≤ w T := fun T => Finset.prod_nonneg (fun j _ => hp0 _)
  have hw1 : ∑ T, w T = 1 := by simp only [hwdef]; rw [sum_prod_pow, hp1, one_pow]
  set cnt : E → (Fin k → α) → ℕ := fun e T => (univ.filter (fun j => f e (T j) = true)).card
    with hcnt
  set m : E → ℝ := fun e => ∑ a, p a * (if f e a then 1 else 0) with hm
  have hm0 : ∀ e, 0 ≤ m e := fun e => Finset.sum_nonneg (fun a _ => by
    apply mul_nonneg (hp0 a); split_ifs <;> norm_num)
  have hgen : ∀ e (z c : ℝ), (∑ a, p a * (if f e a = true then z else 1)) = 1 + (z - 1) * m e := by
    intro e z c
    have : ∀ a, p a * (if f e a = true then z else 1) = p a + (z - 1) * (p a * (if f e a then 1 else 0)) := by
      intro a; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, hp1, ← Finset.mul_sum]
  have hlow : ∀ e, lower e → ∑ T, (if 2 * cnt e T < k then w T else 0) ≤ (17 / 18 : ℝ) ^ k := by
    intro e he
    have hM := markov (fun T => 2 * cnt e T < k) w (fun T => (3 / 2 : ℝ) ^ k * (4 / 9) ^ cnt e T) hw0
      (fun T => by positivity) (fun T hT => by
        have h1 : (3 / 2 : ℝ) ^ (2 * cnt e T) ≤ (3 / 2) ^ k :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (3 / 2 : ℝ) ^ (2 * cnt e T) * (4 / 9) ^ cnt e T = 1 := by
          rw [pow_mul, ← mul_pow]; norm_num
        nlinarith [pow_nonneg (show (0:ℝ) ≤ 4/9 by norm_num) (cnt e T)])
    have heq : ∑ T, w T * ((3 / 2 : ℝ) ^ k * (4 / 9) ^ cnt e T) =
        ((3 / 2 : ℝ) * (1 + (4 / 9 - 1) * m e)) ^ k := by
      rw [mul_pow, ← hgen e (4/9) 0, ← mgf, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp only [hwdef, hcnt]; ring
    rw [heq] at hM
    refine hM.trans ?_
    · have := hl e he
      apply pow_le_pow_left₀ (by nlinarith [hm0 e, (show m e ≤ 1 from by
        have : ∀ a, p a * (if f e a then 1 else 0) ≤ p a := fun a => by
          split_ifs <;> nlinarith [hp0 a]
        calc m e ≤ ∑ a, p a := Finset.sum_le_sum (fun a _ => this a)
          _ = 1 := hp1)])
      simp only [hm] at this ⊢; nlinarith
  have hup : ∀ e, upper e → ∑ T, (if k ≤ 2 * cnt e T then w T else 0) ≤ (17 / 18 : ℝ) ^ k := by
    intro e he
    have hM := markov (fun T => k ≤ 2 * cnt e T) w (fun T => (2 / 3 : ℝ) ^ k * (9 / 4) ^ cnt e T) hw0
      (fun T => by positivity) (fun T hT => by
        have h1 : (2 / 3 : ℝ) ^ (2 * cnt e T) ≤ (2 / 3) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
        have h2 : (2 / 3 : ℝ) ^ (2 * cnt e T) * (9 / 4) ^ cnt e T = 1 := by
          rw [pow_mul, ← mul_pow]; norm_num
        nlinarith [pow_nonneg (show (0:ℝ) ≤ 9/4 by norm_num) (cnt e T)])
    have heq : ∑ T, w T * ((2 / 3 : ℝ) ^ k * (9 / 4) ^ cnt e T) =
        ((2 / 3 : ℝ) * (1 + (9 / 4 - 1) * m e)) ^ k := by
      rw [mul_pow, ← hgen e (9/4) 0, ← mgf, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp only [hwdef, hcnt]; ring
    rw [heq] at hM
    refine hM.trans ?_
    · have := hu e he
      apply pow_le_pow_left₀ (by nlinarith [hm0 e])
      simp only [hm] at this ⊢; nlinarith
  set bad : E → (Fin k → α) → Prop := fun e T => (lower e ∧ 2 * cnt e T < k) ∨ (upper e ∧ k ≤ 2 * cnt e T)
    with hbad
  have hbadE : ∀ e, ∑ T, (if bad e T then w T else 0) ≤ 2 * (17 / 18 : ℝ) ^ k := by
    intro e
    have hsplit : ∑ T, (if bad e T then w T else 0) ≤
        ∑ T, (if lower e ∧ 2 * cnt e T < k then w T else 0) +
          ∑ T, (if upper e ∧ k ≤ 2 * cnt e T then w T else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun T _ => ?_)
      have := hw0 T
      simp only [hbad]
      split_ifs <;> first | linarith | tauto
    have hA : ∑ T, (if lower e ∧ 2 * cnt e T < k then w T else 0) ≤ (17 / 18 : ℝ) ^ k := by
      by_cases he : lower e
      · simpa [he] using hlow e he
      · simp [he]; positivity
    have hB : ∑ T, (if upper e ∧ k ≤ 2 * cnt e T then w T else 0) ≤ (17 / 18 : ℝ) ^ k := by
      by_cases he : upper e
      · simpa [he] using hup e he
      · simp [he]; positivity
    linarith
  have hnum : (Fintype.card E : ℝ) * (2 * (17 / 18 : ℝ) ^ k) < 1 := by
    have hE' : (Fintype.card E : ℝ) ≤ 2 ^ K := by exact_mod_cast hE
    have hr1 : (17 / 18 : ℝ) ^ k ≤ (17 / 18) ^ (256 * K) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h16 : (17 / 18 : ℝ) ^ 16 ≤ 1 / 2 := by norm_num
    have hr2 : (17 / 18 : ℝ) ^ (256 * K) ≤ ((1 / 2 : ℝ) ^ 16) ^ K := by
      rw [show 256 * K = (16 * 16) * K by ring, pow_mul, pow_mul]
      gcongr
    have hr3 : (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ 16) ^ K ≤ 1 / 32768 := by
      rw [← mul_pow]
      calc (2 * (1 / 2 : ℝ) ^ 16) ^ K ≤ 2 * (1 / 2 : ℝ) ^ 16 :=
            pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 32768 := by norm_num
    have hr0 : 0 ≤ (17 / 18 : ℝ) ^ k := by positivity
    calc (Fintype.card E : ℝ) * (2 * (17 / 18 : ℝ) ^ k)
        ≤ 2 ^ K * (2 * ((1 / 2 : ℝ) ^ 16) ^ K) := by
          apply mul_le_mul hE' (by linarith) (by positivity) (by positivity)
      _ = 2 * ((2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ 16) ^ K) := by ring
      _ ≤ 2 * (1 / 32768) := by linarith
      _ < 1 := by norm_num
  by_contra hno
  push Not at hno
  have hall : ∀ T, ∃ e, bad e T := by
    intro T
    obtain ⟨e, he⟩ := hno T
    refine ⟨e, ?_⟩
    simp only [hbad, hcnt]
    by_cases h1 : lower e
    · by_cases h2 : k ≤ 2 * (univ.filter (fun j => f e (T j) = true)).card
      · have := he (fun _ => h2); exact Or.inr ⟨this.1, by omega⟩
      · exact Or.inl ⟨h1, by omega⟩
    · have := he (fun h => absurd h h1); exact Or.inr ⟨this.1, by omega⟩
  have hcover : ∑ T, w T ≤ ∑ T, ∑ e, (if bad e T then w T else 0) := by
    refine Finset.sum_le_sum (fun T _ => ?_)
    obtain ⟨e, he⟩ := hall T
    have := Finset.single_le_sum (f := fun e => if bad e T then w T else 0)
      (fun e _ => by split_ifs <;> simp [hw0 T]) (Finset.mem_univ e)
    simpa [he] using this
  rw [Finset.sum_comm] at hcover
  have : ∑ e, ∑ T, (if bad e T then w T else 0) ≤ ∑ _e : E, 2 * (17 / 18 : ℝ) ^ k :=
    Finset.sum_le_sum (fun e _ => hbadE e)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith
end IPPComplexities.Unconditional.Diag
