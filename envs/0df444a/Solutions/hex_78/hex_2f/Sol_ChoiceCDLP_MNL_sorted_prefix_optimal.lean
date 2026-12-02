-- Prove2me | solution 1 for ChoiceCDLP.MNL.sorted_prefix_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:22:20.014423+00:00
-- url     : https://prove2.me/submissions/d90de9c1-d55c-45d7-9233-f73afda01802

import Definitions.hex_87.hex_ca.Def_ChoiceCDLP_MNL_mnlObjective
import Definitions.hex_85.hex_01.Def_ChoiceCDLP_MNL_relaxedObjective
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
set_option autoImplicit false
noncomputable section
open ChoiceCDLP.MNL

private lemma vertex_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : ∀ j, 0 < v j) (S : Finset ι) :
    (fun j => if j ∈ S then v j else 0) ∈ Set.Icc (0 : ι → ℝ) v := by
  classical
  constructor
  · intro j
    change 0 ≤ if j ∈ S then v j else 0
    by_cases hj : j ∈ S <;> simp [hj, (hv j).le]
  · intro j
    change (if j ∈ S then v j else 0) ≤ v j
    by_cases hj : j ∈ S <;> simp [hj, (hv j).le]

private lemma vertex_objective {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (v₀ : ℝ) (S : Finset ι) :
    relaxedObjective w v₀ (fun j => if j ∈ S then v j else 0) =
      mnlObjective v w v₀ S := by
  classical
  simp [relaxedObjective, mnlObjective, mul_ite, ← Finset.sum_filter]

private lemma relaxed_le_of_offer_bound {ι : Type*} [Fintype ι]
    (v w : ι → ℝ) (v₀ R : ℝ) (hv : ∀ j, 0 < v j) (hv₀ : 0 ≤ v₀)
    (hR : 0 ≤ R) (hbound : ∀ S : Finset ι, mnlObjective v w v₀ S ≤ R)
    (z : ι → ℝ) (hz : z ∈ Set.Icc 0 v) : relaxedObjective w v₀ z ≤ R := by
  classical
  have hlinear (S : Finset ι) : (∑ j ∈ S, (w j - R) * v j) ≤ R * v₀ := by
    by_cases hS : S.Nonempty
    · have hd : 0 < (∑ j ∈ S, v j) + v₀ :=
        add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => hv j) hS) hv₀
      have hb := (div_le_iff₀ hd).mp (hbound S)
      have he : (∑ j ∈ S, (w j - R) * v j) =
          (∑ j ∈ S, w j * v j) - R * (∑ j ∈ S, v j) := by
        simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [he]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using mul_nonneg hR hv₀
  let T : Finset ι := Finset.univ.filter fun j => R ≤ w j
  have hterm (j : ι) :
      (w j - R) * z j ≤ if R ≤ w j then (w j - R) * v j else 0 := by
    by_cases hj : R ≤ w j
    · rw [if_pos hj]
      exact mul_le_mul_of_nonneg_left (hz.2 j) (sub_nonneg.mpr hj)
    · rw [if_neg hj]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hj)) (hz.1 j)
  have hsum : (∑ j, (w j - R) * z j) ≤ R * v₀ := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    have ht := hlinear T
    have he : (∑ j, if R ≤ w j then (w j - R) * v j else 0) =
        ∑ j ∈ T, (w j - R) * v j := by
      simp [T, Finset.sum_filter]
    rw [he] at h
    exact h.trans ht
  have hnum : (∑ j, w j * z j) ≤ R * ((∑ j, z j) + v₀) := by
    have he : (∑ j, (w j - R) * z j) = (∑ j, w j * z j) - R * (∑ j, z j) := by
      simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [he] at hsum
    linarith
  have hd : 0 ≤ (∑ j, z j) + v₀ := add_nonneg (Finset.sum_nonneg (fun j _ => hz.1 j)) hv₀
  rcases eq_or_lt_of_le hd with hd0 | hdpos
  · simp [relaxedObjective, ← hd0, hR]
  · exact (div_le_iff₀ hdpos).mpr hnum

open ChoiceCDLP.MNL

private theorem choice_top_ranked {ι : Type*} [Fintype ι] (v w : ι → ℝ) (v₀ : ℝ)
    (hv : ∀ j, 0 < v j) (hv₀ : 0 ≤ v₀) (hw : ∃ j, 0 ≤ w j) :
    ∃ k : ι, ∀ S : Finset ι, mnlObjective v w v₀ S ≤
      mnlObjective v w v₀ (Finset.univ.filter fun j => w k ≤ w j) := by
  classical
  let F : Finset ι → ℝ := mnlObjective v w v₀
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι)) F
    (by simp)
  have hmax (B : Finset ι) : F B ≤ F S := hS B (Finset.mem_univ B)
  let r := F S
  have hr : 0 ≤ r := by
    simpa [r, F, mnlObjective] using hmax ∅
  have den_pos (B : Finset ι) (hB : B.Nonempty) :
      0 < (∑ j ∈ B, v j) + v₀ := by
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => hv j) hB) hv₀
  have expand (B : Finset ι) :
      (∑ j ∈ B, (w j - r) * v j) =
        (∑ j ∈ B, w j * v j) - r * (∑ j ∈ B, v j) := by
    simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have balance : (∑ j ∈ S, (w j - r) * v j) = r * v₀ := by
    by_cases hSE : S = ∅
    · simp [hSE, r, F, mnlObjective]
    · have hd := den_pos S (Finset.nonempty_iff_ne_empty.mpr hSE)
      have hmul : (∑ j ∈ S, w j * v j) = r * ((∑ j ∈ S, v j) + v₀) := by
        exact (div_eq_iff (ne_of_gt hd)).mp (show mnlObjective v w v₀ S = r from rfl)
      rw [expand]
      nlinarith
  let T := Finset.univ.filter fun j => r ≤ w j
  have hterm (j : ι) :
      (if j ∈ S then (w j - r) * v j else 0) ≤
        (if r ≤ w j then (w j - r) * v j else 0) := by
    split_ifs <;> nlinarith [hv j]
  have hsum : (∑ j ∈ S, (w j - r) * v j) ≤ (∑ j ∈ T, (w j - r) * v j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    simpa [← Finset.sum_filter, T] using h
  have hT : T.Nonempty := by
    by_contra hn
    have ht0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hall (j : ι) : w j < r := by
      have hm : j ∉ T := by rw [ht0]; simp
      simpa [T, not_le] using hm
    by_cases hSE : S = ∅
    · have hz : r = 0 := by simp [r, F, mnlObjective, hSE]
      obtain ⟨j, hj⟩ := hw
      have := hall j
      linarith
    · have hneg : (∑ j ∈ S, (w j - r) * v j) < 0 :=
        Finset.sum_neg (fun j _ => mul_neg_of_neg_of_pos (sub_neg.mpr (hall j)) (hv j))
          (Finset.nonempty_iff_ne_empty.mpr hSE)
      rw [balance] at hneg
      have := mul_nonneg hr hv₀
      linarith
  have hFT : r ≤ F T := by
    change r ≤ (∑ j ∈ T, w j * v j) / ((∑ j ∈ T, v j) + v₀)
    apply (le_div_iff₀ (den_pos T hT)).2
    rw [balance, expand] at hsum
    nlinarith
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image T w hT
  have heq : (Finset.univ.filter fun j => w k ≤ w j) = T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hkr : r ≤ w k := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_trans hkr h⟩
    · intro h
      exact hmin j h
  refine ⟨k, fun B => ?_⟩
  rw [heq]
  exact le_trans (hmax B) hFT


open ChoiceCDLP.MNL in
theorem solution (s : ℕ) (v w : Fin s → ℝ) (v₀ : ℝ)
    (hv : ∀ i, 0 < v i) (hv₀ : 0 ≤ v₀) (hw : Antitone w) (hw_nonneg : ∃ i, 0 ≤ w i) :
    ∃ istar : Fin s, (fun i => if i ≤ istar then v i else 0) ∈ Set.Icc 0 v ∧
      ∀ z ∈ Set.Icc 0 v,
        relaxedObjective w v₀ z ≤
          relaxedObjective w v₀ (fun i => if i ≤ istar then v i else 0) := by
  classical
  obtain ⟨k, hk⟩ := choice_top_ranked v w v₀ hv hv₀ hw_nonneg
  let T : Finset (Fin s) := Finset.univ.filter fun j => w k ≤ w j
  have hT : T.Nonempty := ⟨k, by simp [T]⟩
  obtain ⟨istar, histar, hmaxi⟩ := Finset.exists_max_image T (fun i => i) hT
  have hmem (i : Fin s) : i ∈ T ↔ i ≤ istar := by
    constructor
    · intro hi
      exact hmaxi i hi
    · intro hi
      have hwki : w k ≤ w istar := (Finset.mem_filter.mp histar).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwki.trans (hw hi)⟩
  have heq : (fun i => if i ≤ istar then v i else 0) =
      (fun i => if i ∈ T then v i else 0) := by
    funext i
    simp only [hmem i]
  have hbound (S : Finset (Fin s)) :
      mnlObjective v w v₀ S ≤ mnlObjective v w v₀ T := hk S
  have hR : 0 ≤ mnlObjective v w v₀ T := by
    simpa [mnlObjective] using hbound ∅
  refine ⟨istar, ?_, ?_⟩
  · rw [heq]
    exact vertex_mem_box v hv T
  · intro z hz
    rw [heq, vertex_objective]
    exact relaxed_le_of_offer_bound v w v₀ _ hv hv₀ hR hbound z hz
