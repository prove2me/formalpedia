-- Prove2me | solution 1 for DimFreeShadow.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:34.987251+00:00
-- url     : https://prove2.me/submissions/fdea2854-e0d9-4f55-8c12-1d06ada9d40d

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_21.hex_2b.Def_DimFreeShadow_outputKernel
import Theorems.hex_6a.hex_b9.Thm_DimFreeShadow_lemma_4_3
import Theorems.hex_ba.hex_f4.Thm_DimFreeShadow_lemma_4_1

set_option autoImplicit false

open DimFreeShadow

theorem solution {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (N : ℕ) (hN : 1 ≤ N)
    (M : ℕ) (hM : 1 ≤ M) (E : Fin M → Matrix d d ℂ) (hE : ∀ j, QAlgorithms.IsEffect (E j)) :
    ∑ x, p x * ⨆ j : Fin M,
        |(E j * ρ x).trace.re - ∑ y, outputKernel p ρ N y x * (E j * ρ y).trace.re| ≤
      Real.sqrt (Real.log (2 * M) / N) := by
  classical
  -- the bias of observable `j` at `x`
  set δ : X → Fin M → ℝ := fun x j =>
    (E j * ρ x).trace.re - ∑ y, outputKernel p ρ N y x * (E j * ρ y).trace.re with hδ
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hjmax : ∀ x, ∃ j ∈ (Finset.univ : Finset (Fin M)), ∀ j' ∈ (Finset.univ : Finset (Fin M)),
      |δ x j'| ≤ |δ x j| := fun x => Finset.exists_max_image _ (fun j => |δ x j|) hne
  choose jstar _ hjstar using hjmax
  -- labels: (observable, sign) encoded in `Fin (M * 2)`
  let enc : Fin M × Fin 2 ≃ Fin (M * 2) := finProdFinEquiv
  let sgn : X → Fin 2 := fun x => if 0 ≤ δ x (jstar x) then 0 else 1
  let lab : X → Fin (M * 2) := fun x => enc (jstar x, sgn x)
  let W : X → Fin (M * 2) → ℝ := fun x a => if a = lab x then 1 else 0
  let A : Fin (M * 2) → Matrix d d ℂ := fun a =>
    if (enc.symm a).2 = 0 then E (enc.symm a).1 else 1 - E (enc.symm a).1
  have hW0 : ∀ x a, 0 ≤ W x a := fun x a => by simp only [W]; split_ifs <;> norm_num
  have hW1 : ∀ x, ∑ a, W x a = 1 := fun x => by simp [W]
  have hA : ∀ a, QAlgorithms.IsEffect (A a) := by
    intro a
    simp only [A]
    split_ifs
    · exact hE _
    · exact ⟨(hE _).2, by simpa using (hE _).1⟩
  have hL := DimFreeShadow.lemma_4_1 p ρ hp hsum hρ N hN
  obtain ⟨_, _, _, _, _, hrow, _, hrev⟩ := hL
  have h43 := DimFreeShadow.lemma_4_3 p ρ hp hsum hρ N hN (M * 2) W hW0 hW1 A hA
  -- evaluate the two terms
  have hT1 : ∑ x, ∑ a, p x * W x a * (A a * ρ x).trace.re = ∑ x, p x * (A (lab x) * ρ x).trace.re := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (lab x)]
    · simp [W]
    · intro b _ hb; simp [W, hb]
    · simp
  have hT2 : ∑ x, ∑ y, ∑ a, p x * outputKernel p ρ N y x * W y a * (A a * ρ x).trace.re =
      ∑ x, p x * ∑ y, outputKernel p ρ N y x * (A (lab x) * ρ y).trace.re := by
    have e1 : ∀ x y, ∑ a, p x * outputKernel p ρ N y x * W y a * (A a * ρ x).trace.re =
        p x * outputKernel p ρ N y x * (A (lab y) * ρ x).trace.re := by
      intro x y
      rw [Finset.sum_eq_single (lab y)]
      · simp [W]
      · intro b _ hb; simp [W, hb]
      · simp
    simp_rw [e1]
    -- reversibility
    have e2 : ∀ x y, p x * outputKernel p ρ N y x * (A (lab y) * ρ x).trace.re =
        p y * outputKernel p ρ N x y * (A (lab y) * ρ x).trace.re := by
      intro x y; rw [hrev x y]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => e2 x y))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hdiff : ∀ x, (A (lab x) * ρ x).trace.re - ∑ y, outputKernel p ρ N y x * (A (lab x) * ρ y).trace.re =
      |δ x (jstar x)| := by
    intro x
    have hdec : enc.symm (lab x) = (jstar x, sgn x) := by simp [lab]
    simp only [A, hdec]
    by_cases hs : 0 ≤ δ x (jstar x)
    · have : sgn x = 0 := by simp [sgn, hs]
      rw [if_pos this, abs_of_nonneg hs]
    · have : sgn x = 1 := by simp [sgn, hs]
      rw [if_neg (by rw [this]; decide), abs_of_neg (not_le.mp hs)]
      have hr := hrow x
      simp only [hδ]
      have e : ∀ z, ((1 - E (jstar x)) * ρ z).trace.re = 1 - (E (jstar x) * ρ z).trace.re := by
        intro z
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, (hρ z).2]
        simp
      simp_rw [e, mul_sub, mul_one, Finset.sum_sub_distrib, hr]
      ring
  have hsup : ∀ x, ⨆ j : Fin M, |δ x j| = |δ x (jstar x)| := by
    intro x
    haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    apply le_antisymm
    · exact ciSup_le (fun j => hjstar x j (Finset.mem_univ _))
    · exact le_ciSup (Set.finite_range (fun j => |δ x j|)).bddAbove (jstar x)
  have hmain : ∑ x, p x * ⨆ j : Fin M, |δ x j| =
      ∑ x, ∑ a, p x * W x a * (A a * ρ x).trace.re -
        ∑ x, ∑ y, ∑ a, p x * outputKernel p ρ N y x * W y a * (A a * ρ x).trace.re := by
    rw [hT1, hT2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hsup, ← hdiff, mul_sub]
  have hk : Real.log ((M * 2 : ℕ) : ℝ) = Real.log (2 * M) := by push_cast; ring_nf
  rw [hk] at h43
  show ∑ x, p x * ⨆ j : Fin M, |δ x j| ≤ _
  rw [hmain]
  exact (le_abs_self _).trans h43
