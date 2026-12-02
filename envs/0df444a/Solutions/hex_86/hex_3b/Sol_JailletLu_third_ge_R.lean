-- Prove2me | solution 1 for JailletLu.third_ge_R
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:37:03.310153+00:00
-- url     : https://prove2.me/submissions/91c94ab6-cbe3-4908-8f21-47ecd0c0b13e

import Mathlib
import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible
import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder
import Definitions.hex_f8.hex_f4.Def_JailletLu_fTot
import Definitions.hex_f1.hex_0f.Def_JailletLu_beta
import Definitions.hex_45.hex_f2.Def_JailletLu_sA
import Definitions.hex_2d.hex_8f.Def_JailletLu_R
import Definitions.hex_9c.hex_aa.Def_JailletLu_third
import Theorems.hex_a8.hex_90.Thm_JailletLu_claim3
import Theorems.hex_b7.hex_c0.Thm_JailletLu_m_symm
import Theorems.hex_20.hex_1a.Thm_JailletLu_concavity_sum_ge
import Theorems.hex_8e.hex_af.Thm_JailletLu_sq_sum_ge
import Theorems.hex_1e.hex_e3.Thm_JailletLu_cross_sum_le
open JailletLu MeasureTheory Set

private theorem jl_mi_nonneg {A I : Type*} [Fintype A] [DecidableEq A]
    (r : I → ℝ) (f : A → I → ℝ) (ord : I → List (Option A))
    (i : I) (b c : Option A) : 0 ≤ mi r f ord i b c := by
  exact ENNReal.toReal_nonneg

private theorem jl_mi_le_f {A I : Type*} [Fintype A] [DecidableEq A]
    (r : I → ℝ) (f : A → I → ℝ) (ord : I → List (Option A))
    (a : A) (b : Option A) (i : I) (hf : 0 ≤ f a i) :
    mi r f ord i (some a) b ≤ f a i := by
  unfold mi
  have hsub : {x : ℝ | x ∈ Icc 0 (r i) ∧ x ∈ J r f ord i (some a) ∧
      rot (r i) x ∈ J r f ord i b} ⊆ J r f ord i (some a) := fun x hx => hx.2.1
  have hm := measure_mono (μ := volume) hsub
  by_cases ha : some a ∈ ord i
  · have hj : volume (J r f ord i (some a)) = ENNReal.ofReal (f a i) := by
      rw [J, if_pos ha, Real.volume_Icc]
      simp [fA]
    rw [hj] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hf)
  · rw [show volume (J r f ord i (some a)) = 0 by simp [J, ha]] at hm
    rw [le_antisymm hm bot_le, ENNReal.toReal_zero]
    exact hf


theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (a : A) (ha : 0 < fTot f a) :
    R (fTot f a) (beta r f ord a) (sA r f ord a) ≤ third r f ord a / fTot f a := by
  have hm0 (b c : Option A) : 0 ≤ m r f ord b c := by
    unfold m
    exact Finset.sum_nonneg fun i _ => jl_mi_nonneg r f ord i b c
  have hrow (u : A) (b : Option A) : m r f ord (some u) b ≤ fTot f u := by
    unfold m fTot
    exact Finset.sum_le_sum fun i _ => jl_mi_le_f r f ord u b i (hf.1 u i)
  have hsym := (m_symm E r hr n f hf ord hord).2
  have hstar1 (b : Option A) : fStar f b ≤ 1 := by
    cases b with
    | none => simp [fStar]
    | some u => exact hf.2.2.1 u
  have hmf (b : Option A) : m r f ord b (some a) ≤ fStar f b := by
    cases b with
    | none =>
      rw [hsym none (some a), fStar]
      exact (hrow a none).trans (hf.2.2.1 a)
    | some u => exact hrow u (some a)
  have hnonneg (b : Option A) : 0 ≤ g (fStar f b) (m r f ord b (some a)) := by
    have hy0 := (hm0 b (some a)).trans (hmf b)
    have hmono := (claim3.1 (fStar f b) hy0 (hstar1 b)).2.2.2.monotoneOn
    have hh := hmono (show (0:ℝ) ∈ Icc 0 (fStar f b) from ⟨le_rfl,hy0⟩)
      (show m r f ord b (some a) ∈ Icc 0 (fStar f b) from ⟨hm0 b (some a),hmf b⟩)
      (hm0 b (some a))
    simpa only [g,sub_self] using hh
  have hsum0 : 0 ≤ ∑ b ∈ Astar a, g (fStar f b) (m r f ord b (some a)) :=
    Finset.sum_nonneg (fun b _ => hnonneg b)
  have hcross := cross_sum_le E r hr n f hf ord hord a
  have hcross2 : (∑ b ∈ Astar a, g (fStar f b) (m r f ord b (some a))) ^ 2 ≤
      (Real.exp (-1) * (sA r f ord a-beta r f ord a)+g 1 (beta r f ord a))^2 := by
    have h := mul_le_mul hcross hcross hsum0 (hsum0.trans hcross)
    simpa only [pow_two] using h
  have hchord := concavity_sum_ge E r hr n f hf ord hord a
  have hsq := sq_sum_ge E r hr n f hf ord hord a
  have hc : 0 ≤ 1 / Real.exp 1 := by positivity
  have hd : 0 ≤ 1 / (2 * Real.exp 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hchord hc
  have h2 := mul_le_mul_of_nonneg_left hcross2 hd
  have h3 := mul_le_mul_of_nonneg_left hsq hd
  unfold R third
  rw [one_div, ← div_eq_inv_mul]
  apply (div_le_div_iff_of_pos_right ha).2
  simp only [one_div] at h1 h2 h3 ⊢
  nlinarith only [h1,h2,h3]
