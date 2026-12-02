-- Prove2me | solution 1 for NestedLogitAssort.PartialCapture.zhat_at_most_one_fractional
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:27.827317+00:00
-- url     : https://prove2.me/submissions/a6cf1028-effd-4cdf-a5cd-5f7729cb2c2d

import Mathlib
import Definitions.hex_3c.hex_01.Def_NestedLogitAssort_PartialCapture_zhat
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

namespace Round3Fractional
open NestedLogitAssort.PartialCapture
variable {M : Type*} {n : ℕ}
noncomputable def pre (I : Instance M n) (i : M) (ε : ℝ) (j : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => l < j ∧ I.v i l ≤ ε), I.v i l

lemma bounds (I : Instance M n) (i : M) (ε : ℝ) (j : Fin n)
    (hv : 0 ≤ I.v i j) (h0 : 0 < zhat I i ε j) (h1 : zhat I i ε j < 1) :
    I.v i j ≤ ε ∧ pre I i ε j < ε ∧ ε < pre I i ε j + I.v i j := by
  unfold zhat at h0 h1
  dsimp only at h0 h1
  by_cases he : I.v i j ≤ ε
  · rw [if_pos he] at h0 h1
    by_cases hz : I.v i j = 0
    · rw [if_pos hz] at h1
      exact False.elim (lt_irrefl _ h1)
    · rw [if_neg hz] at h0 h1
      have hvp : 0 < I.v i j := lt_of_le_of_ne hv (Ne.symm hz)
      change 0 < min 1 (max 0 ((ε - pre I i ε j) / I.v i j)) at h0
      change min 1 (max 0 ((ε - pre I i ε j) / I.v i j)) < 1 at h1
      have hl : 0 < (ε - pre I i ε j) / I.v i j :=
        (lt_max_iff.mp (lt_min_iff.mp h0).2).resolve_left (lt_irrefl 0)
      have hu : (ε - pre I i ε j) / I.v i j < 1 :=
        (le_max_right _ _).trans_lt ((min_lt_iff.mp h1).resolve_left (lt_irrefl 1))
      have ha : 0 < ε - pre I i ε j := (div_pos_iff_of_pos_right hvp).mp hl
      have hb : ε - pre I i ε j < I.v i j := by
        have := (div_lt_iff₀ hvp).mp hu
        simpa using this
      exact ⟨he, by linarith, by linarith⟩
  · rw [if_neg he] at h0
    exact False.elim (lt_irrefl _ h0)

lemma pre_increase (I : Instance M n) (i : M) (ε : ℝ) (hv : ∀ l, 0 ≤ I.v i l)
    (j k : Fin n) (hjk : j < k) (hj : I.v i j ≤ ε) :
    pre I i ε j + I.v i j ≤ pre I i ε k := by
  classical
  let A := Finset.univ.filter (fun l : Fin n => l < j ∧ I.v i l ≤ ε)
  let B := Finset.univ.filter (fun l : Fin n => l < k ∧ I.v i l ≤ ε)
  have hnot : j ∉ A := by simp [A]
  have hsub : insert j A ⊆ B := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hj⟩
    · obtain ⟨_, hlj, hlv⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj.trans hjk, hlv⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hv l)
  rw [Finset.sum_insert hnot] at h
  change I.v i j + pre I i ε j ≤ pre I i ε k at h
  linarith
end Round3Fractional

open NestedLogitAssort.PartialCapture

theorem solution {M : Type*} [Fintype M] {n : ℕ}
    (I : Instance M n)
    (hv0 : 0 ≤ I.v0) (hw0 : ∀ i, 0 ≤ I.w0 i) (hv : ∀ i j, 0 ≤ I.v i j)
    (hr : ∀ i j, 0 ≤ I.r i j) (hanti : ∀ i, Antitone (I.r i))
    (hγ0 : ∀ i, 0 ≤ I.γ i) (hγ1 : ∀ i, I.γ i ≤ 1)
    (i : M) (ε : ℝ) (hε : 0 ≤ ε) (j k : Fin n)
    (hj0 : 0 < zhat I i ε j) (hj1 : zhat I i ε j < 1)
    (hk0 : 0 < zhat I i ε k) (hk1 : zhat I i ε k < 1) :
    j = k := by
  have hj := Round3Fractional.bounds I i ε j (hv i j) hj0 hj1
  have hk := Round3Fractional.bounds I i ε k (hv i k) hk0 hk1
  rcases lt_trichotomy j k with hjk | heq | hkj
  · have h := Round3Fractional.pre_increase I i ε (hv i) j k hjk hj.1
    linarith [hj.2.2, hk.2.1]
  · exact heq
  · have h := Round3Fractional.pre_increase I i ε (hv i) k j hkj hk.1
    linarith [hk.2.2, hj.2.1]
