-- Prove2me | solution 1 for DeliberationMatching.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:13.859364+00:00
-- url     : https://prove2.me/submissions/47fef58d-520e-4089-8af2-5cbb4c46e2d1

import Mathlib
import Definitions.hex_02.hex_b0.Def_DeliberationMatching_DeliberationOutcome
import Definitions.hex_34.hex_7f.Def_DeliberationMatching_SocialChoiceRules

set_option autoImplicit false

open DeliberationMatching

open PctDistortion
open scoped Classical

private lemma profiles (C : Type) [Fintype C] (hC : 2 ≤ Fintype.card C) :
    ∃ (E : Election (Fin 3) C) (out : Fin 3 → Fin 3 → C → C → Prop)
      (D : ℝ → Fin 3 ⊕ C → Fin 3 ⊕ C → ℝ) (B A : C), A ≠ B ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPseudometric (D t) ∧ Consistent E (D t) ∧
        IsDeliberationOutcome (D t) out ∧
        ∀ c, socialCost (D t) c = if c = B then 4 - 2 * t else 2 + 2 * t := by
  let : LinearOrder C := LinearOrder.lift' _ (Fintype.equivFin C).injective
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp hC
  obtain ⟨B, _, hB⟩ := Finset.exists_max_image Finset.univ (fun c : C => c) Finset.univ_nonempty
  obtain ⟨A, hA⟩ := exists_ne B
  have top (c : C) : c ≤ B := hB c (Finset.mem_univ c)
  let out := fun (u v : Fin 3) (c d : C) => if u = 0 ∨ v = 0 then d < c else c < d
  let E : Election (Fin 3) C := ⟨fun v => out v v, by
    intro v
    by_cases h : v = 0
    · simp only [out, h, or_self, if_true]
      exact inferInstanceAs (IsStrictTotalOrder C (Function.swap (fun a b : C => a < b)))
    · simp only [out, h, or_self, if_false]
      infer_instance⟩
  let pos := fun (t : ℝ) (v : Fin 3) => if v = 0 then 2 else t
  let f : ℝ → Fin 3 ⊕ C → ℝ := fun t => Sum.elim (pos t) (fun c => if c = B then 2 else 0)
  let D := fun t x y => dist (f t x) (f t y)
  refine ⟨E, out, D, B, A, hA, ?_⟩
  intro t ht ht'
  have hv (v : Fin 3) : 0 ≤ pos t v ∧ pos t v ≤ 2 := by
    dsimp [pos]; split <;> constructor <;> linarith
  have hd (v : Fin 3) (c : C) : vcDist (D t) v c = if c = B then 2 - pos t v else pos t v := by
    by_cases h : c = B
    · simp [vcDist, D, f, h, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hv v).2)]
    · simp [vcDist, D, f, h, Real.dist_eq, abs_of_nonneg (hv v).1]
  have he (u v : Fin 3) (c d : C) (h : out u v c d) :
      vcDist (D t) u c + vcDist (D t) v c ≤ vcDist (D t) u d + vcDist (D t) v d := by
    simp only [hd]
    dsimp only [out] at h
    split at h
    · rename_i h0
      have hne : d ≠ B := (h.trans_le (top c)).ne
      have hsum : 2 ≤ pos t u + pos t v := by
        rcases h0 with rfl | rfl <;> simp [pos] <;> split <;> linarith
      simp only [if_neg hne]; split <;> linarith
    · rename_i h0
      have hne : c ≠ B := (h.trans_le (top d)).ne
      have hsum : pos t u + pos t v ≤ 2 := by
        rw [not_or] at h0
        simp only [pos, if_neg h0.1, if_neg h0.2]; linarith
      simp only [if_neg hne]; split <;> linarith
  have hflip (u v : Fin 3) (c d : C) (h : c ≠ d) : out u v c d ↔ ¬out u v d c := by
    dsimp only [out]
    split <;> rcases lt_or_gt_of_ne h with h'|h' <;> simp [h', h'.not_gt]
  refine ⟨⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩,
    fun v c d h => by linarith [he v v c d h], ⟨?_, hflip, ?_⟩, ?_⟩
  · intro u v c d; simp only [out, or_comm]
  · intro u v c d h
    have hne : c ≠ d := by rintro rfl; exact lt_irrefl _ h
    exact (hflip _ _ _ _ hne).mpr fun hh => h.not_ge (he _ _ _ _ hh)
  · intro c
    simp only [socialCost, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, hd]
    by_cases h : c = B <;> norm_num [pos, h, show (2 : Fin 3) ≠ 0 by decide] <;> ring

theorem solution (C : Type) [Fintype C] (hC : 2 ≤ Fintype.card C) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
      ∀ S : RandRule V C,
        ∃ (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (out : V → V → C → C → Prop),
          IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
          ∃ B : C, 0 < socialCost D B ∧ 3 / 2 * socialCost D B ≤ lotteryCost D (S E out) := by
  classical
  refine ⟨Fin 3, inferInstance, inferInstance, ?_⟩
  intro S
  obtain ⟨E, out, D, B, A, hA, hp⟩ := profiles C hC
  obtain ⟨d₀, e₀, o₀, c₀⟩ := hp 0 le_rfl zero_le_one
  obtain ⟨d₁, e₁, o₁, c₁⟩ := hp 1 zero_le_one le_rfl
  let p := S E out
  have hsum : ∑ c, (p c).toReal = 1 := by
    have hh := p.tsum_coe
    rw [tsum_fintype] at hh
    rw [← ENNReal.toReal_sum (fun c _ => p.apply_ne_top c), hh, ENNReal.toReal_one]
  have ht : lotteryCost (D 0) p + lotteryCost (D 1) p = 6 := by
    unfold lotteryCost
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ c, (p c).toReal * 6 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← mul_add, c₀, c₁]
        split <;> ring
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  by_cases h : 3 ≤ lotteryCost (D 0) p
  · refine ⟨E, D 0, out, d₀, e₀, o₀, A, by norm_num [c₀, hA], ?_⟩
    norm_num [c₀, hA]; exact h
  · refine ⟨E, D 1, out, d₁, e₁, o₁, B, by norm_num [c₁], ?_⟩
    change 3 / 2 * socialCost (D 1) B ≤ lotteryCost (D 1) p
    norm_num [c₁]; linarith
