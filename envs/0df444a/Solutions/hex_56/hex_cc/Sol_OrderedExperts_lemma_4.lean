-- Prove2me | solution 1 for OrderedExperts.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:39:26.976709+00:00
-- url     : https://prove2.me/submissions/209f25c8-06cb-4a75-b1f7-8dff1cc2aba6

import Definitions.hex_c0.hex_14.Def_OrderedExperts_phi
import Definitions.hex_b8.hex_cc.Def_OrderedExperts_gamma
import Definitions.hex_66.hex_1a.Def_OrderedExperts_massOC
import Definitions.hex_13.hex_2f.Def_OrderedExperts_IsFloored
open Finset

open OrderedExperts

namespace OrderedExpertsAux

theorem tele (S p : ℕ → ℝ) (b m : ℕ) (hb : 0 < p b) (hbS : p b ≤ S b)
    (hp : ∀ n, b ≤ n → n < m → 0 < p (n + 1))
    (hS : ∀ n, b ≤ n → n < m → S (n + 1) = S n + p (n + 1)) :
    ∀ n, b ≤ n → n ≤ m → 0 < S n ∧ ∑ j ∈ Icc b n, p j / S j ^ 2 ≤ 2 / S b - 1 / S n := by
  intro n hbn
  induction n, hbn using Nat.le_induction with
  | base =>
    intro _
    have hSb : 0 < S b := lt_of_lt_of_le hb hbS
    refine ⟨hSb, ?_⟩
    rw [Icc_self, sum_singleton]
    have h1 : p b / S b ^ 2 ≤ 1 / S b := by
      rw [div_le_div_iff₀ (by positivity) hSb]
      nlinarith
    have e : 2 / S b - 1 / S b = 1 / S b := by ring
    rw [e]
    exact h1
  | succ n hbn ih =>
    intro hn
    obtain ⟨hSn, ih'⟩ := ih (by omega)
    have hpn := hp n hbn (by omega)
    have hSn1 := hS n hbn (by omega)
    have hpos : 0 < S (n + 1) := by rw [hSn1]; linarith
    refine ⟨hpos, ?_⟩
    rw [sum_Icc_succ_top (by omega)]
    have hstep : p (n + 1) / S (n + 1) ^ 2 ≤ 1 / S n - 1 / S (n + 1) := by
      have hnum : 1 * S (n + 1) - S n * 1 = p (n + 1) := by rw [hSn1]; ring
      rw [div_sub_div _ _ hSn.ne' hpos.ne', hnum]
      apply div_le_div_of_nonneg_left hpn.le (by positivity)
      nlinarith
    linarith

theorem aux2 (X pa pb C O Λ : ℝ) (hpa : 0 < pa) (hpb : 0 < pb) (hC : 0 < C) (hO : 0 < O)
    (hΛ : 0 < Λ) (hX : X ≤ (pa * pb) ^ 2 / C ^ 2 * (2 / O)) :
    X / (2 * (1 / (4 * Λ) * (pa * pb / C))) ≤ 4 * Λ * (pa * pb / (O * C)) := by
  have hd : 0 < 2 * (1 / (4 * Λ) * (pa * pb / C)) := by positivity
  rw [div_le_iff₀ hd]
  have e : 4 * Λ * (pa * pb / (O * C)) * (2 * (1 / (4 * Λ) * (pa * pb / C))) =
      (pa * pb) ^ 2 / C ^ 2 * (2 / O) := by
    field_simp
  rw [e]
  exact hX

theorem aux3 (pj pa pb CCj OCj C : ℝ) (hC : 0 < C) (hCC : C ≤ CCj) (hO : 0 < OCj)
    (hpj : 0 ≤ pj) :
    pj * (pa * pb / (CCj * OCj)) ^ 2 ≤ (pa * pb) ^ 2 / C ^ 2 * (pj / OCj ^ 2) := by
  have e1 : pj * (pa * pb / (CCj * OCj)) ^ 2 = (pa * pb) ^ 2 * (pj / OCj ^ 2) * (1 / CCj ^ 2) := by
    ring
  have e2 : (pa * pb) ^ 2 / C ^ 2 * (pj / OCj ^ 2) = (pa * pb) ^ 2 * (pj / OCj ^ 2) * (1 / C ^ 2) := by
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left
  · exact one_div_le_one_div_of_le (pow_pos hC 2) (pow_le_pow_left₀ hC.le hCC 2)
  · positivity

end OrderedExpertsAux

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ℝ) (π : ℕ → ℝ), IsFloored m ξ π →
      (∀ a ∈ Icc 1 m,
        (∑ j ∈ Icc a m, π j * phi π j 0 a ^ 2) / π a ≤ C * (π a / massCC π 1 a)) ∧
      (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ m →
        (∑ j ∈ Icc b m, π j * phi π j a b ^ 2) / (2 * gamma m ξ π a b) ≤
          C * bigLambda m ξ * (π a * π b / (massOC π a b * massCC π a b))) := by
  refine ⟨4, by norm_num, ?_⟩
  intro m ξ π hπ
  obtain ⟨hξ0, hξ1, hfl, hsum⟩ := hπ
  have hπpos : ∀ r, 1 ≤ r → r ≤ m → 0 < π r := fun r h1 h2 => by
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact lt_of_lt_of_le (div_pos hξ0 (by linarith)) (hfl r (mem_Icc.mpr ⟨h1, h2⟩))
  constructor
  · intro a ha
    rw [mem_Icc] at ha
    have hπa := hπpos a ha.1 ha.2
    have hbS : π a ≤ massCC π 1 a := by
      unfold massCC
      exact single_le_sum (f := π) (fun r hr => (hπpos r (mem_Icc.mp hr).1
        (by have := (mem_Icc.mp hr).2; omega)).le) (mem_Icc.mpr ⟨ha.1, le_rfl⟩)
    have hCa : 0 < massCC π 1 a := lt_of_lt_of_le hπa hbS
    have ht := OrderedExpertsAux.tele (massCC π 1) π a m hπa hbS
      (fun n h1 h2 => hπpos (n + 1) (by omega) (by omega))
      (fun n h1 h2 => by unfold massCC; rw [sum_Icc_succ_top (by omega)]) m ha.2 le_rfl
    have hsumeq : ∑ j ∈ Icc a m, π j * phi π j 0 a ^ 2 =
        π a ^ 2 * ∑ j ∈ Icc a m, π j / massCC π 1 j ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mem_Icc] at hj
      unfold phi
      rw [if_pos ⟨rfl, ha.1, hj.1⟩]
      ring
    rw [hsumeq]
    have h2 : ∑ j ∈ Icc a m, π j / massCC π 1 j ^ 2 ≤ 2 / massCC π 1 a := by
      have h3 := ht.2
      have h4 : 0 ≤ 1 / massCC π 1 m := one_div_nonneg.mpr ht.1.le
      linarith
    have h5 : 0 ≤ π a / massCC π 1 a := div_nonneg hπa.le hCa.le
    calc (π a ^ 2 * ∑ j ∈ Icc a m, π j / massCC π 1 j ^ 2) / π a
        = π a * ∑ j ∈ Icc a m, π j / massCC π 1 j ^ 2 := by
          rw [pow_two, mul_assoc, mul_div_cancel_left₀ _ hπa.ne']
      _ ≤ π a * (2 / massCC π 1 a) := mul_le_mul_of_nonneg_left h2 hπa.le
      _ = 2 * (π a / massCC π 1 a) := by ring
      _ ≤ 4 * (π a / massCC π 1 a) := by linarith
  · intro a b ha hab hbm
    have hπa := hπpos a ha (by omega)
    have hπb := hπpos b (by omega) hbm
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hΛ : 0 < bigLambda m ξ := by
      unfold bigLambda
      have : 0 ≤ Real.log (m / ξ) := Real.log_nonneg (by rw [le_div_iff₀ hξ0]; linarith)
      linarith
    have hOj : ∀ j, b ≤ j → j ≤ m → π j ≤ massOC π a j := by
      intro j h1 h2
      unfold massOC
      exact single_le_sum (f := π) (fun r hr => (hπpos r (by have := (mem_Ioc.mp hr).1; omega)
        (by have := (mem_Ioc.mp hr).2; omega)).le) (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have hO : 0 < massOC π a b := lt_of_lt_of_le hπb (hOj b le_rfl hbm)
    have hC : 0 < massCC π a b := by
      unfold massCC
      exact lt_of_lt_of_le hπa (single_le_sum (f := π) (fun r hr =>
        (hπpos r (by have := (mem_Icc.mp hr).1; omega)
          (by have := (mem_Icc.mp hr).2; omega)).le) (mem_Icc.mpr ⟨le_rfl, hab.le⟩))
    have hCC : ∀ j, b ≤ j → j ≤ m → massCC π a b ≤ massCC π a j := by
      intro j h1 h2
      unfold massCC
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        rw [mem_Icc] at hr ⊢
        omega
      · intro r hr _
        exact (hπpos r (by have := (mem_Icc.mp hr).1; omega)
          (by have := (mem_Icc.mp hr).2; omega)).le
    have ht := OrderedExpertsAux.tele (massOC π a) π b m hπb (hOj b le_rfl hbm)
      (fun n h1 h2 => hπpos (n + 1) (by omega) (by omega))
      (fun n h1 h2 => by unfold massOC; rw [sum_Ioc_succ_top (by omega)]) m hbm le_rfl
    have h2 : ∑ j ∈ Icc b m, π j / massOC π a j ^ 2 ≤ 2 / massOC π a b := by
      have h3 := ht.2
      have h4 : 0 ≤ 1 / massOC π a m := one_div_nonneg.mpr ht.1.le
      linarith
    have hX : ∑ j ∈ Icc b m, π j * phi π j a b ^ 2 ≤
        (π a * π b) ^ 2 / massCC π a b ^ 2 * (2 / massOC π a b) := by
      calc ∑ j ∈ Icc b m, π j * phi π j a b ^ 2
          ≤ ∑ j ∈ Icc b m, (π a * π b) ^ 2 / massCC π a b ^ 2 * (π j / massOC π a j ^ 2) := by
            apply sum_le_sum
            intro j hj
            rw [mem_Icc] at hj
            have hπj := hπpos j (by omega) hj.2
            unfold phi
            rw [if_neg (by omega : ¬ (a = 0 ∧ 1 ≤ b ∧ b ≤ j)), if_pos ⟨ha, hab, hj.1⟩]
            exact OrderedExpertsAux.aux3 _ _ _ _ _ _ hC (hCC j hj.1 hj.2)
              (lt_of_lt_of_le hπj (hOj j hj.1 hj.2)) hπj.le
        _ = (π a * π b) ^ 2 / massCC π a b ^ 2 * ∑ j ∈ Icc b m, π j / massOC π a j ^ 2 := by
            rw [mul_sum]
        _ ≤ (π a * π b) ^ 2 / massCC π a b ^ 2 * (2 / massOC π a b) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    unfold gamma
    rw [min_eq_left hab.le, max_eq_right hab.le]
    exact OrderedExpertsAux.aux2 _ _ _ _ _ _ hπa hπb hC hO hΛ hX
