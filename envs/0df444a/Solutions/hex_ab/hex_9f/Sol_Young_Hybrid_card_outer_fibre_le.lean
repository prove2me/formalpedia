-- Prove2me | solution 1 for Young.Hybrid.card_outer_fibre_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:11:01.494483+00:00
-- url     : https://prove2.me/submissions/62794158-b1bf-4676-8cff-0de6caceac0d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Theorems.hex_1d.hex_82.Thm_Young_Hybrid_card_smooth_le
import Theorems.hex_aa.hex_33.Thm_Young_Hybrid_fac_qM
import Theorems.hex_27.hex_b6.Thm_Young_Hybrid_fac_qO
import Theorems.hex_cc.hex_8c.Thm_Young_Hybrid_fac_qP
import Theorems.hex_d3.hex_a9.Thm_Young_Hybrid_fac_qR
import Theorems.hex_c0.hex_1b.Thm_Young_Hybrid_factorization_fpart
import Theorems.hex_4e.hex_b5.Thm_Young_Hybrid_fpart_ne_zero
import Theorems.hex_f5.hex_57.Thm_Young_Hybrid_outer_of_validInner
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/















/-! ### The outer tuple depends only on smooth parts -/



theorem fac_sp (n m p : ℕ) :
    (sp n m).factorization p = if 0 < n.factorization p then m.factorization p else 0 := by
  unfold sp; convert factorization_fpart _ _ p

theorem sp_ne_zero (n m : ℕ) : sp n m ≠ 0 := fpart_ne_zero _ _

theorem sp_dvd (n : ℕ) {m : ℕ} (hm : m ≠ 0) : sp n m ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (sp_ne_zero _ _) hm]
  intro p; rw [fac_sp]; split_ifs <;> omega

theorem primeFactors_sp_subset (n m : ℕ) : (sp n m).primeFactors ⊆ n.primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac_sp] at hp
  split_ifs at hp with h
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  · exact absurd rfl hp

theorem outer_eq_sp_right (q₁ q₂ : ℕ) : outer q₁ q₂ = outer q₁ (sp q₁ q₂) := by
  simp only [outer, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) (fpart_ne_zero _ _) fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, fac_sp]
    split_ifs <;> omega





theorem sp_mem_smoothSet {n m Q : ℕ} (hm : m ∈ Icc 1 Q) : sp n m ∈ smoothSet n Q := by
  rw [mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  rw [smoothSet, mem_filter, mem_Icc]
  exact ⟨⟨Nat.one_le_iff_ne_zero.2 (sp_ne_zero _ _),
    (Nat.le_of_dvd (by omega) (sp_dvd n hm0)).trans hm.2⟩, primeFactors_sp_subset n m⟩

/-- For fixed `q₁`, few outer tuples. -/
theorem card_image_outer_right (q₁ : ℕ) {Q : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 Q) :
    #(B.image (outer q₁)) ≤ #(smoothSet q₁ Q) := by
  refine (card_le_card fun o ho ↦ ?_).trans (card_image_le (s := smoothSet q₁ Q) (f := outer q₁))
  obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 ho
  exact mem_image.2 ⟨sp q₁ q₂, sp_mem_smoothSet (hB hq₂), (outer_eq_sp_right q₁ q₂).symm⟩







end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

open scoped Classical in
/-- **(4.25)**: the outer tuples carrying a given `q₁` number `≪_ε (q₁ Q)^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q q₁ : ℕ) (A B : Finset ℕ), 0 ∉ A → B ⊆ Icc 1 Q → q₁ ≠ 0 →
      (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) : ℝ) ≤
          C * (q₁ : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  obtain ⟨C, hC, hCb⟩ := card_smooth_le hε
  refine ⟨C, hC, fun Q q₁ A B hA hB hq₁ ↦ ?_⟩
  have hB0 : 0 ∉ B := fun h ↦ by have := mem_Icc.1 (hB h); omega
  have hsub : (((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
      ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) ⊆ B.image (outer q₁) := by
    intro o ho
    rw [mem_filter] at ho
    obtain ⟨ho, x, hx, hq⟩ := ho
    have := outer_of_validInner hA hB0 ho hx
    rw [hq] at this
    exact mem_image.2 ⟨x.2 * oX₂ o, hx.2.1, this⟩
  calc (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) : ℝ)
      ≤ #(B.image (outer q₁)) := by exact_mod_cast card_le_card hsub
    _ ≤ #(smoothSet q₁ Q) := by exact_mod_cast card_image_outer_right q₁ hB
    _ ≤ C * (q₁ : ℝ) ^ ε * (Q : ℝ) ^ ε := hCb q₁ Q hq₁
