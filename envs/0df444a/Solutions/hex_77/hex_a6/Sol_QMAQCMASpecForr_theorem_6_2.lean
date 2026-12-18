-- Prove2me | solution 1 for QMAQCMASpecForr.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:33.528+00:00
-- url     : https://prove2.me/submissions/27a995c4-670e-4d44-87e7-257f6bff1de9

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel
import Theorems.hex_ea.hex_90.Thm_QMAQCMASpecForr_lemma_6_1

set_option autoImplicit false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Theorem62Proof

variable {n q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]

lemma prefixMass_nonneg (A : QAlg n ((Fin q → Bool) × Anc)) (U Δ : Finset (Cube n))
    (w : Fin q → Bool) (k : ℕ) (x : Cube n) : 0 ≤ prefixMass A U Δ w k x := by
  unfold prefixMass
  positivity

lemma samplerDist_nonneg (A : QAlg n ((Fin q → Bool) × Anc)) (U : Finset (Cube n))
    (w : Fin q → Bool) (Δ : Finset (Cube n)) (y : Cube n) : 0 ≤ samplerDist A U w Δ y := by
  unfold samplerDist
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact le_refl 0
  · have := prefixMass_nonneg A U Δ w k y
    have : 0 ≤ ∑ x ∈ Δ, prefixMass A U Δ w k x :=
      Finset.sum_nonneg fun x _ => prefixMass_nonneg A U Δ w k x
    linarith
  · exact prefixMass_nonneg A U Δ w k y |>.trans (by simp)

lemma cumRounds_nonneg (A : QAlg n ((Fin q → Bool) × Anc)) (S U : Finset (Cube n))
    (w : Fin q → Bool) (m : ℕ) : ∀ Δ, 0 ≤ cumRounds A S U w m Δ := by
  induction m with
  | zero => intro Δ; simp [cumRounds]
  | succ m ih =>
    intro Δ
    rw [cumRounds]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (samplerDist_nonneg A U w Δ y) (ih _)

end Theorem62Proof

open Theorem62Proof

/-- **Theorem 6.2 (Good samplers from QCMA algorithms)** (arXiv:2511.09551v2, p. 31). -/
theorem solution (n q t v : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (hS : numS A = t) (hU : numU A = t)
    (hA : SolvesSF A) (S U : Finset (Cube n)) (hyes : (59 : ℝ) / 100 ≤ SF S U)
    (hno : ∀ Δ : Finset (Cube n), Δ ⊆ S → Δ.card ≤ v → SF Δ U ≤ (57 : ℝ) / 100) :
    (1 / (2 : ℝ) ^ q) * (1 / (36 * (t : ℝ) ^ 2)) ^ v ≤ cumSamplerSuccess A v S U := by
  obtain ⟨w₀, hw₀⟩ := (hA S U).1 hyes
  set c : ℝ := 1 / (36 * (t : ℝ) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  -- each round, started from a found set `Δ ⊆ S` of size `≤ v`, succeeds w.p. `≥ c`
  have key : ∀ m : ℕ, ∀ Δ : Finset (Cube n), Δ ⊆ S → Δ.card + m ≤ v →
      c ^ m ≤ cumRounds A S U w₀ m Δ := by
    intro m
    induction m with
    | zero => intro Δ _ _; simp [cumRounds]
    | succ m ih =>
      intro Δ hΔ hcard
      rw [cumRounds]
      have hstep : ∀ y ∈ S \ Δ, samplerDist A U w₀ Δ y * c ^ m ≤
          samplerDist A U w₀ Δ y * cumRounds A S U w₀ m (insert y Δ) := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
        have hyD : y ∉ Δ := (Finset.mem_sdiff.mp hy).2
        apply mul_le_mul_of_nonneg_left _ (samplerDist_nonneg A U w₀ Δ y)
        apply ih
        · exact Finset.insert_subset hyS hΔ
        · rw [Finset.card_insert_of_notMem hyD]
          omega
      have hsucc : c ≤ samplerSuccess A S U w₀ Δ :=
        lemma_6_1 n q t Anc A hS hU hA S U Δ hyes hΔ (hno Δ hΔ (by omega)) w₀ hw₀
      calc c ^ (m + 1) = c * c ^ m := by ring
        _ ≤ samplerSuccess A S U w₀ Δ * c ^ m :=
          mul_le_mul_of_nonneg_right hsucc (pow_nonneg hc0 m)
        _ = ∑ y ∈ S \ Δ, samplerDist A U w₀ Δ y * c ^ m := by
          unfold samplerSuccess
          rw [Finset.sum_mul]
        _ ≤ ∑ y ∈ S \ Δ, samplerDist A U w₀ Δ y * cumRounds A S U w₀ m (insert y Δ) :=
          Finset.sum_le_sum hstep
  have h0 : c ^ v ≤ cumRounds A S U w₀ v ∅ := key v ∅ (Finset.empty_subset S) (by simp)
  unfold cumSamplerSuccess
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc c ^ v ≤ cumRounds A S U w₀ v ∅ := h0
    _ ≤ ∑ w : Fin q → Bool, cumRounds A S U w v ∅ :=
      Finset.single_le_sum (f := fun w => cumRounds A S U w v ∅)
        (fun w _ => cumRounds_nonneg A S U w v ∅) (Finset.mem_univ w₀)
