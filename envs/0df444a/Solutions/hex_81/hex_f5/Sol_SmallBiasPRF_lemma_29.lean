-- Prove2me | solution 1 for SmallBiasPRF.lemma_29
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:40:42.284459+00:00
-- url     : https://prove2.me/submissions/00f1d5b6-ee73-4180-a0ce-e1a55ce7e558
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_2f.hex_1b.Def_SmallBiasPRF_Lambda
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly
import Theorems.hex_99.hex_da.Thm_SmallBiasPRF_lemma_17
import Theorems.hex_5b.hex_b7.Thm_SmallBiasPRF_lemma_18
import Theorems.hex_5d.hex_66.Thm_SmallBiasPRF_lemma_24

set_option autoImplicit false

namespace SB29
open SmallBiasPRF

lemma uavg3 (f : ZMod 3 → ℝ) : uavg f = (f 0 + f 1 + f 2) / 3 := by
  unfold uavg
  rw [ZMod.card]
  congr 1
  exact Fin.sum_univ_three f

lemma uavg_le_const {κ : Type*} [Fintype κ] [Nonempty κ] (f : κ → ℝ) (c : ℝ)
    (h : ∀ k, f k ≤ c) : uavg f ≤ c := by
  unfold uavg
  have hc : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc ∑ k, f k ≤ ∑ _k : κ, c := Finset.sum_le_sum fun k _ => h k
    _ = c * (Fintype.card κ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma avg_bound {κ : Type*} [Fintype κ] [Nonempty κ] (p : κ → Prop) [DecidablePred p]
    (f : κ → ℝ) (Ψ : ℝ) (hΨ : 0 ≤ Ψ) (hin : ∀ k, p k → f k ≤ 10 / 9 * Ψ)
    (hout : ∀ k, ¬ p k → f k ≤ 5 / 6 * Ψ)
    (hcount : 16 * (Finset.univ.filter p).card ≤ 9 * Fintype.card κ) :
    uavg f ≤ 95 / 96 * Ψ := by
  unfold uavg
  have hc : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ)) p
  rw [Finset.card_univ] at hsplit
  have h1 : ∑ k, f k ≤ ∑ k, (if p k then 10 / 9 * Ψ else 5 / 6 * Ψ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact hin k hk
    · exact hout k hk
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have hcR : (16 : ℝ) * ((Finset.univ.filter p).card : ℝ) ≤ 9 * (Fintype.card κ : ℝ) := by
    exact_mod_cast hcount
  have hsR : ((Finset.univ.filter p).card : ℝ) + ((Finset.univ.filter fun k => ¬ p k).card : ℝ)
      = (Fintype.card κ : ℝ) := by exact_mod_cast hsplit
  have h2 : (0 : ℝ) ≤ Ψ * (9 * ((Finset.univ.filter fun k => ¬ p k).card : ℝ) -
      7 * ((Finset.univ.filter p).card : ℝ)) := mul_nonneg hΨ (by linarith)
  nlinarith [h1, h2, hsR]

lemma per_in (g g1 g2 : ℕ) (l0 l1 l2 : ℝ) (hl0 : l0 ≤ 1) (h1 : 0 ≤ l1 ∧ l1 ≤ 1)
    (h2 : 0 ≤ l2 ∧ l2 ≤ 1) (hg1 : g1 = g ∨ g1 = g + 1) (hg2 : g2 = g ∨ g2 = g + 1)
    (hnot : ¬ (g < g1 ∧ g < g2)) :
    (l0 * (4 / 3 : ℝ) ^ g + l1 * (4 / 3 : ℝ) ^ g1 + l2 * (4 / 3 : ℝ) ^ g2) / 3 ≤
      10 / 9 * (4 / 3 : ℝ) ^ g := by
  have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ g := by positivity
  have a0 : l0 * (4 / 3 : ℝ) ^ g ≤ (4 / 3 : ℝ) ^ g := mul_le_of_le_one_left hp.le hl0
  have a1 : l1 * (4 / 3 : ℝ) ^ g ≤ (4 / 3 : ℝ) ^ g := mul_le_of_le_one_left hp.le h1.2
  have a2 : l2 * (4 / 3 : ℝ) ^ g ≤ (4 / 3 : ℝ) ^ g := mul_le_of_le_one_left hp.le h2.2
  rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl
  · linarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact absurd ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩ hnot

lemma per_out (g g1 g2 : ℕ) (l0 l1 l2 : ℝ) (hl0 : l0 ≤ 1) (h1 : 0 ≤ l1 ∧ l1 ≤ 1)
    (h2 : 0 ≤ l2 ∧ l2 ≤ 1) (hg1 : g1 + 1 = g) (hg2 : g2 + 1 = g) :
    (l0 * (4 / 3 : ℝ) ^ g + l1 * (4 / 3 : ℝ) ^ g1 + l2 * (4 / 3 : ℝ) ^ g2) / 3 ≤
      5 / 6 * (4 / 3 : ℝ) ^ g := by
  subst hg1
  have : g2 = g1 := by omega
  subst this
  have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ g2 := by positivity
  have a1 : l1 * (4 / 3 : ℝ) ^ g2 ≤ (4 / 3 : ℝ) ^ g2 := mul_le_of_le_one_left hp.le h1.2
  have a2 : l2 * (4 / 3 : ℝ) ^ g2 ≤ (4 / 3 : ℝ) ^ g2 := mul_le_of_le_one_left hp.le h2.2
  rw [pow_succ]
  nlinarith

lemma per_zero (g1 g2 : ℕ) (l1 l2 : ℝ) (h1 : 0 ≤ l1 ∧ l1 ≤ 1 ∧ (g1 = 0 → l1 = 1 / 9))
    (h2 : 0 ≤ l2 ∧ l2 ≤ 1 ∧ (g2 = 0 → l2 = 1 / 9)) (hg1 : g1 = 0 ∨ g1 = 0 + 1)
    (hg2 : g2 = 0 ∨ g2 = 0 + 1) (hnot : ¬ (0 < g1 ∧ 0 < g2)) :
    ((1 / 9 : ℝ) * (4 / 3 : ℝ) ^ 0 + l1 * (4 / 3 : ℝ) ^ g1 + l2 * (4 / 3 : ℝ) ^ g2) / 3 ≤
      95 / 96 * (4 / 3 : ℝ) ^ 0 := by
  rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl
  · rw [h1.2.2 rfl, h2.2.2 rfl]; norm_num
  · rw [h1.2.2 rfl]; norm_num; linarith [h2.2.1]
  · rw [h2.2.2 rfl]; norm_num; linarith [h1.2.1]
  · exact absurd ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ hnot

/-- The abstract potential computation. -/
lemma core {κ : Type*} [Fintype κ] [Nonempty κ] (g : ℕ) (l0 : ℝ) (g1 g2 : κ → ℕ)
    (l1 l2 : κ → ℝ) (p : κ → Prop) [DecidablePred p]
    (hl0 : l0 ≤ 1) (hl0' : g = 0 → l0 = 1 / 9) (hl0'' : 1 ≤ g → l0 = 1)
    (hl1 : ∀ k, 0 ≤ l1 k ∧ l1 k ≤ 1 ∧ (g1 k = 0 → l1 k = 1 / 9))
    (hl2 : ∀ k, 0 ≤ l2 k ∧ l2 k ≤ 1 ∧ (g2 k = 0 → l2 k = 1 / 9))
    (hout : ∀ k, ¬ p k → g1 k + 1 = g ∧ g2 k + 1 = g)
    (hin : ∀ k, p k → (g1 k = g ∨ g1 k = g + 1) ∧ (g2 k = g ∨ g2 k = g + 1))
    (hnot : ∀ k, ¬ (g < g1 k ∧ g < g2 k))
    (hcount : 1 ≤ g → 16 * (Finset.univ.filter p).card ≤ 9 * Fintype.card κ) :
    uavg (fun k => (l0 * (4 / 3 : ℝ) ^ g + l1 k * (4 / 3 : ℝ) ^ g1 k +
        l2 k * (4 / 3 : ℝ) ^ g2 k) / 3) ≤ 95 / 96 * (4 / 3 : ℝ) ^ g ∧
      l0 * uavg (fun k => ((4 / 3 : ℝ) ^ g + (4 / 3 : ℝ) ^ g1 k + (4 / 3 : ℝ) ^ g2 k) / 3) ≤
        95 / 96 * (4 / 3 : ℝ) ^ g := by
  have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ g := by positivity
  have one : ∀ x : ℝ, x = 1 * x := fun x => (one_mul x).symm
  by_cases hg : 1 ≤ g
  · constructor
    · exact avg_bound p _ _ hp.le
        (fun k hk => per_in g _ _ _ _ _ hl0 ⟨(hl1 k).1, (hl1 k).2.1⟩ ⟨(hl2 k).1, (hl2 k).2.1⟩
          (hin k hk).1 (hin k hk).2 (hnot k))
        (fun k hk => per_out g _ _ _ _ _ hl0 ⟨(hl1 k).1, (hl1 k).2.1⟩ ⟨(hl2 k).1, (hl2 k).2.1⟩
          (hout k hk).1 (hout k hk).2) (hcount hg)
    · rw [hl0'' hg, one_mul]
      refine avg_bound p _ _ hp.le (fun k hk => ?_) (fun k hk => ?_) (hcount hg)
      · have := per_in g (g1 k) (g2 k) 1 1 1 le_rfl ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
          (hin k hk).1 (hin k hk).2 (hnot k)
        simpa only [one_mul] using this
      · have := per_out g (g1 k) (g2 k) 1 1 1 le_rfl ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
          (hout k hk).1 (hout k hk).2
        simpa only [one_mul] using this
  · have hg0 : g = 0 := by omega
    subst hg0
    have hall : ∀ k, p k := by
      intro k
      by_contra hk
      have := (hout k hk).1
      omega
    constructor
    · rw [hl0' rfl]
      exact uavg_le_const _ _ fun k => per_zero _ _ _ _ (hl1 k) (hl2 k) (hin k (hall k)).1
        (hin k (hall k)).2 (hnot k)
    · rw [hl0' rfl]
      have h : uavg (fun k => ((4 / 3 : ℝ) ^ 0 + (4 / 3 : ℝ) ^ g1 k + (4 / 3 : ℝ) ^ g2 k) / 3) ≤
          10 / 9 * (4 / 3 : ℝ) ^ 0 := by
        refine uavg_le_const _ _ fun k => ?_
        have := per_in 0 (g1 k) (g2 k) 1 1 1 le_rfl ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
          (hin k (hall k)).1 (hin k (hall k)).2 (hnot k)
        simpa only [one_mul] using this
      norm_num at h ⊢
      linarith

end SB29

open SmallBiasPRF in
theorem solution (n : ℕ) [NeZero n] (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (S : (Fin n → ZMod 2) → ZMod 3) {κ : Type*} [Fintype κ] [Nonempty κ]
    (L : κ → Module.Dual (ZMod 2) (VB B))
    (hcount : 1 ≤ gap X ω S → 16 * {k : κ | L k ∈ Nspace X ω S}.ncard ≤ 9 * Fintype.card κ) :
    uavg (fun k : κ => uavg fun ρ : ZMod 3 =>
        Lambda B (addUpd S ρ (updOfDual (L k))) ^ 2 * Psi X ω (addUpd S ρ (updOfDual (L k)))) ≤
        95 / 96 * Psi X ω S ∧
      Lambda B S ^ 2 * uavg (fun k : κ => uavg fun ρ : ZMod 3 =>
        Psi X ω (addUpd S ρ (updOfDual (L k)))) ≤ 95 / 96 * Psi X ω S := by
  classical
  have hl : ∀ T : (Fin n → ZMod 2) → ZMod 3, 0 ≤ Lambda B T ^ 2 ∧ Lambda B T ^ 2 ≤ 1 ∧
      (gap X ω T = 0 → Lambda B T ^ 2 = 1 / 9) ∧ (1 ≤ gap X ω T → Lambda B T ^ 2 = 1) := by
    intro T
    have h17 := lemma_17 B hB T
    have h18 := (lemma_18 n B hB X ω hω T).2
    by_cases hT : IsNoncontracting B T
    · have e : Lambda B T ^ 2 = 1 := by rw [← sq_abs, h17.1 hT]; norm_num
      have hg := h18.mpr hT
      exact ⟨sq_nonneg _, e.le, fun h0 => by omega, fun _ => e⟩
    · have e : Lambda B T ^ 2 = 1 / 9 := by rw [← sq_abs, h17.2 hT]; norm_num
      exact ⟨sq_nonneg _, by rw [e]; norm_num, fun _ => e, fun h1 => absurd (h18.mp h1) hT⟩
  have hS0 : ∀ U : (Fin n → ZMod 2) → ZMod 2, addUpd S 0 U = S := by
    intro U
    funext a
    unfold addUpd
    rw [zero_mul, add_zero]
  have h24 := fun k => lemma_24 n B hB X ω hω S (L k)
  have hc := SB29.core (κ := κ) (gap X ω S) (Lambda B S ^ 2)
    (fun k => gap X ω (addUpd S 1 (updOfDual (L k))))
    (fun k => gap X ω (addUpd S 2 (updOfDual (L k))))
    (fun k => Lambda B (addUpd S 1 (updOfDual (L k))) ^ 2)
    (fun k => Lambda B (addUpd S 2 (updOfDual (L k))) ^ 2)
    (fun k => L k ∈ Nspace X ω S)
    (hl S).2.1 (hl S).2.2.1 (hl S).2.2.2
    (fun k => ⟨(hl _).1, (hl _).2.1, (hl _).2.2.1⟩)
    (fun k => ⟨(hl _).1, (hl _).2.1, (hl _).2.2.1⟩)
    (fun k hk => ⟨((h24 k).1 1 (by decide)).1 hk, ((h24 k).1 2 (by decide)).1 hk⟩)
    (fun k hk => ⟨((h24 k).1 1 (by decide)).2 hk, ((h24 k).1 2 (by decide)).2 hk⟩)
    (fun k => (h24 k).2)
    (fun hg => by
      have h := hcount hg
      rw [Set.ncard_eq_toFinset_card'] at h
      simpa using h)
  have e1 : (fun k : κ => uavg fun ρ : ZMod 3 =>
        Lambda B (addUpd S ρ (updOfDual (L k))) ^ 2 * Psi X ω (addUpd S ρ (updOfDual (L k)))) =
      fun k => (Lambda B S ^ 2 * (4 / 3 : ℝ) ^ gap X ω S +
        Lambda B (addUpd S 1 (updOfDual (L k))) ^ 2 *
          (4 / 3 : ℝ) ^ gap X ω (addUpd S 1 (updOfDual (L k))) +
        Lambda B (addUpd S 2 (updOfDual (L k))) ^ 2 *
          (4 / 3 : ℝ) ^ gap X ω (addUpd S 2 (updOfDual (L k)))) / 3 := by
    funext k
    rw [SB29.uavg3, hS0]
    rfl
  have e2 : (fun k : κ => uavg fun ρ : ZMod 3 => Psi X ω (addUpd S ρ (updOfDual (L k)))) =
      fun k => ((4 / 3 : ℝ) ^ gap X ω S +
        (4 / 3 : ℝ) ^ gap X ω (addUpd S 1 (updOfDual (L k))) +
        (4 / 3 : ℝ) ^ gap X ω (addUpd S 2 (updOfDual (L k)))) / 3 := by
    funext k
    rw [SB29.uavg3, hS0]
    rfl
  rw [e1, e2]
  exact hc
