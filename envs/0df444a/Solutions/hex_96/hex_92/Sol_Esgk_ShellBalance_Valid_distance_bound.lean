-- Prove2me | solution 1 for Esgk.ShellBalance.Valid.distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @mysticflounder
-- created : 2026-12-14T06:44:08.390643+00:00
-- url     : https://prove2.me/submissions/92ebfebb-59b3-4f8e-8cf9-735ef8df24ce

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Mathlib
import Definitions.hex_0d.hex_a1.Def_Esgk_EquidistantWitnessCounts
import Definitions.hex_94.hex_95.Def_Esgk_ThinAnnulus
import Definitions.hex_cd.hex_d0.Def_Esgk_ShellCheck

namespace Esgk.ShellBalance

theorem of_every {f : Nat → Bool} {n : Nat} (h : every f n = true)
    {k : Nat} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : k = n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem of_perLeaf {j i : Nat} {f : Nat → Bool} (h : perLeaf j i f = true)
    {k : Nat} (hk : k < 9) (hp : possible j i k = true) : f k = true := by
  simpa [hp] using of_every h hk

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open Finset

theorem offset_comparison {E : Type*} (edges dom : Finset E)
    (κ : E → E) (α H L : E → ℝ) (Y : ℝ)
    (sub : dom ⊆ edges) (maps : ∀ e ∈ dom, κ e ∈ edges)
    (inj : Set.InjOn κ ↑dom)
    (matchOffset : ∀ e ∈ dom, H e = L (κ e))
    (onDom : ∀ e ∈ dom, α e = 2)
    (offDom : ∀ e ∈ edges, e ∉ dom → α e ≤ 1)
    (hY : 0 ≤ Y) (hH : ∀ e ∈ edges, 0 ≤ H e) (hL : ∀ e ∈ edges, L e ≤ Y) :
    0 ≤ ∑ e ∈ edges, (H e - L e + Y * (2 - α e)) := by
  classical
  have hs : dom.image κ ⊆ edges := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact maps e he
  have him : ∑ e ∈ dom.image κ, (Y - L e) ≤ ∑ e ∈ edges, (Y - L e) :=
    sum_le_sum_of_subset_of_nonneg hs fun e he _ ↦ sub_nonneg.mpr (hL e he)
  rw [sum_image inj] at him
  have hdom : ∑ e ∈ dom, (Y - H e - Y * (2 - α e)) ≤ ∑ e ∈ edges, (Y - L e) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) him
    intro e he
    rw [matchOffset e he, onDom e he]
    ring
  have hfull : ∑ e ∈ edges, (Y - H e - Y * (2 - α e)) ≤ ∑ e ∈ edges, (Y - L e) := by
    rw [← sum_sdiff sub]
    refine le_trans (add_le_of_nonpos_left (sum_nonpos ?_)) hdom
    intro e he
    obtain ⟨hm, hn⟩ := mem_sdiff.mp he
    have hp := mul_nonneg hY (sub_nonneg.mpr (offDom e hm hn))
    linarith [hH e hm]
  have h := sub_nonneg.mpr hfull
  rw [← sum_sub_distrib] at h
  refine le_trans h (le_of_eq (sum_congr rfl ?_))
  intro e _
  ring

theorem pair_balance {E : Type*} (edges dom : Finset E)
    (κ : E → E) (α H L W : E → ℝ) (Y : ℝ)
    (sub : dom ⊆ edges) (maps : ∀ e ∈ dom, κ e ∈ edges)
    (inj : Set.InjOn κ ↑dom)
    (matchOffset : ∀ e ∈ dom, H e = L (κ e))
    (onDom : ∀ e ∈ dom, α e = 2)
    (offDom : ∀ e ∈ edges, e ∉ dom → α e ≤ 1)
    (hY : 0 ≤ Y) (hH : ∀ e ∈ edges, 0 ≤ H e) (hL : ∀ e ∈ edges, L e ≤ Y)
    (hW : ∀ e ∈ edges, 0 ≤ W e) :
    0 ≤ ∑ e ∈ edges,
      (2 * (W e + H e - L e) - α e * W e + 2 * Y * (2 - α e)) := by
  have bound := offset_comparison edges dom κ α H L Y sub maps inj matchOffset
    onDom offDom hY hH hL
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) bound
  rw [mul_sum] at h
  refine le_trans h (sum_le_sum ?_)
  intro e he
  have ha : α e ≤ 2 := by
    by_cases hd : e ∈ dom
    · exact (onDom e hd).le
    · linarith [offDom e he hd]
  linarith [mul_nonneg (sub_nonneg.mpr ha) (hW e he)]

noncomputable def rowH (j : Fin 9) : ℝ :=
  (match (j : ℕ) with
    | 0 | 1 | 2 => 0
    | 3 => -6223233
    | 4 => -7228889
    | 5 => -8585723
    | 6 => -8883699
    | 7 => -10014559
    | _ => -11020229) / 100000000

noncomputable def rowV (j : Fin 9) : ℝ :=
  (match (j : ℕ) with
    | 0 => 18188794
    | 1 => 21218945
    | 2 => 22916184
    | 3 => 7035277
    | 4 => 6957364
    | 5 => 6708358
    | 6 => 5451948
    | 7 => 3446343
    | _ => 0) / 100000000

noncomputable def cellCost (j : Fin 9) (n D : ℝ) : ℝ :=
  (37542601 / 100000000) * (n - 1) + 2 * (6187828 / 100000000) +
    rowH j * (1 - ((21 + (j.val : ℝ)) / 30) ^ 2) +
    rowV j * (451 / 400 * (n - 1) - 3 * D)

theorem cell_bounds (j : Fin 9) {n D : ℝ} (hn : 2 ≤ n) (hc : cellCost j n D ≤ D) :
    37542601 / 100000000 * n - 1 / 3 < D ∧
    (608 ≤ n → 3 / 8 * n + (n - 608) / 2350 < D) := by
  fin_cases j <;> norm_num [cellCost, rowH, rowV] at hc <;>
    constructor
  all_goals first | (intro h; linarith) | linarith

theorem finite_bound {n : ℕ} {D : ℝ} (hn : 2 ≤ n) (cell : Fin n → Fin 9)
    (inside : D ≤ 451 / 1200 * (n : ℝ) - 1 / 3 →
      (∑ z, cellCost (cell z) (n : ℝ) D) ≤ n * D) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < D ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < D) := by
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : D ≤ 451 / 1200 * (n : ℝ) - 1 / 3
  · have hex : ∃ z, cellCost (cell z) (n : ℝ) D ≤ D := by
      by_contra! hbad
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
      have hlt : (∑ _z : Fin n, D) < ∑ z, cellCost (cell z) (n : ℝ) D :=
        sum_lt_sum_of_nonempty hne fun z _ ↦ hbad z
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      exact (not_lt.mpr (inside h)) hlt
    obtain ⟨z, hz⟩ := hex
    exact cell_bounds _ hr hz
  · constructor
    · linarith
    · intro hlarge
      linarith

end Esgk.ShellBalance

namespace Esgk
open EuclideanGeometry

theorem numDistances_eq_numDistancesOrdered_of_injective {n : ℕ} {p : Config n}
    (hp : Function.Injective p) :
    NumDistances p = NumDistancesOrdered p := by
  unfold NumDistances NumDistancesOrdered OrderedDistanceValues distinctDistances Config.toFinset
  congr 1
  apply Finset.Subset.antisymm
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨pair, hpair_mem, hpair_dist⟩ := hr
    rw [Finset.mem_offDiag] at hpair_mem
    obtain ⟨hx_mem, hy_mem, hxy_ne⟩ := hpair_mem
    rw [Finset.mem_image] at hx_mem hy_mem
    obtain ⟨i, _, hpi⟩ := hx_mem
    obtain ⟨j, _, hpj⟩ := hy_mem
    rw [Finset.mem_image]
    refine ⟨(i, j), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      intro (hij : i = j)
      apply hxy_ne
      rw [← hpi, ← hpj, hij]
    · simp only
      rw [hpi, hpj]
      exact hpair_dist
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨ij, hij_mem, hij_dist⟩ := hr
    rw [Finset.mem_filter] at hij_mem
    obtain ⟨_, hij_ne⟩ := hij_mem
    rw [Finset.mem_image]
    refine ⟨(p ij.1, p ij.2), ?_, hij_dist⟩
    rw [Finset.mem_offDiag]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.mem_image]; exact ⟨ij.1, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_image]; exact ⟨ij.2, Finset.mem_univ _, rfl⟩
    · intro h; exact hij_ne (hp h)

end Esgk

namespace Esgk
open EuclideanGeometry
open Filter
open scoped Classical

variable {n : ℕ}

theorem fixedDistance_card_le_three {p : Config n}
    (hgp : InGeneralPosition (Config.toFinset p)) (c : Point) (r : ℝ) :
    ((Config.toFinset p).filter (fun x ↦ dist x c = r)).card ≤ 3 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := (Config.toFinset p).filter (fun x ↦ dist x c = r)) (n := 4) (by omega)
  have hTX : T ⊆ Config.toFinset p := hTsub.trans (Finset.filter_subset _ _)
  have hcos : Cospherical (SetLike.coe T) := by
    refine ⟨c, r, ?_⟩
    intro x hx
    have hxT : x ∈ T := by simpa using hx
    have hxf := hTsub hxT
    rw [Finset.mem_filter] at hxf
    exact hxf.2
  exact hgp.2 T hTX hTcard hcos

end Esgk

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {n : ℕ} {α : Type*}

theorem distanceOutNeighborsAtValue_card_le_three {p : Config n}
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (i : Fin n) (r : ℝ) :
    (DistanceOutNeighborsAtValue p i r).card ≤ 3 := by
  classical
  let S : Finset Point := (Config.toFinset p).filter (fun x => dist x (p i) = r)
  have hcard_le : (DistanceOutNeighborsAtValue p i r).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun j => p j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, DistanceOutNeighborsAtValue, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      obtain ⟨_hne, hdist⟩ := hj
      change p j ∈ (Config.toFinset p).filter (fun x => dist x (p i) = r)
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · rw [dist_comm]
        exact hdist
    · intro _a _ha _b _hb hab
      exact hp hab
  exact hcard_le.trans (fixedDistance_card_le_three hgp (p i) r)

theorem distanceDegreeProfile_sum_eq_pred (p : Config n) (i : Fin n) :
    ∑ r ∈ OrderedDistanceValues p, (DistanceOutNeighborsAtValue p i r).card = n - 1 := by
  classical
  let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase i
  let f : Fin n → ℝ := fun j ↦ dist (p i) (p j)
  have hmaps : ∀ j ∈ s, f j ∈ OrderedDistanceValues p := by
    intro j hj
    rw [OrderedDistanceValues, Finset.mem_image]
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by simpa [s, Finset.mem_erase, ne_comm] using hj⟩
  have hfiber' :
      ∑ r ∈ OrderedDistanceValues p, (s.filter (fun j ↦ f j = r)).card = s.card := by
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcard : s.card = n - 1 := by
    simp [s, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← hfiber']
  apply Finset.sum_congr rfl
  intro r _hr
  have hfilter : s.filter (fun j ↦ f j = r) = DistanceOutNeighborsAtValue p i r := by
    ext j
    simp [s, f, DistanceOutNeighborsAtValue, ne_comm]
  rw [hfilter]

end Esgk

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {n : ℕ}

lemma sum_sqDistance_expand (p : Config n) (i : Fin n) :
    ∑ j, dist (p i) (p j) ^ 2 =
      (n : ℝ) * ‖p i‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 -
        2 * @inner ℝ Point _ (p i) (∑ j, p j) := by
  simp_rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right]
  simp_rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← inner_sum, ← sum_inner, real_inner_comm (∑ j, p j) (p i)]
  ring

lemma sum_sqDistance_eq_sum_outDegree_mul (p : Config n) (i : Fin n) :
    ∑ j, dist (p i) (p j) ^ 2 =
      ∑ r ∈ OrderedDistanceValues p,
        ((DistanceOutNeighborsAtValue p i r).card : ℝ) * r ^ 2 := by
  classical
  have hdiag : (∑ j, dist (p i) (p j) ^ 2) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        dist (p i) (p j) ^ 2 := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => dist (p i) (p j) ^ 2) (a := i) (by simp)
    simpa only [dist_self, pow_two, zero_mul, add_zero] using h.symm
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      dist (p i) (p j) ∈ OrderedDistanceValues p := by
    intro j hj
    rw [OrderedDistanceValues, Finset.mem_image]
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by simpa [Finset.mem_erase, ne_comm] using hj⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Fin n)).erase i)
    (t := OrderedDistanceValues p)
    (g := fun j => dist (p i) (p j)) hmaps (fun r : ℝ => r ^ 2)
  rw [hdiag, ← hfiber]
  apply Finset.sum_congr rfl
  intro r _hr
  have hcard :
      (((Finset.univ : Finset (Fin n)).erase i).filter
        (fun j => dist (p i) (p j) = r)).card =
      (DistanceOutNeighborsAtValue p i r).card := by
    congr 1
    ext j
    simp [DistanceOutNeighborsAtValue, ne_comm]
  rw [← hcard]
  simp [mul_comm]

end Esgk

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {n : ℕ}

theorem fixedDistance_card_le_three_of_noFourCocircular {A : Config n}
    (hgp4 : ∀ T ⊆ Config.toFinset A, T.card = 4 → ¬Cospherical (SetLike.coe T))
    (c : Point) (r : ℝ) :
    ((Config.toFinset A).filter (fun x ↦ dist x c = r)).card ≤ 3 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq
      (s := (Config.toFinset A).filter (fun x ↦ dist x c = r))
      (n := 4) (by omega)
  have hTA : T ⊆ Config.toFinset A := hTsub.trans (Finset.filter_subset _ _)
  have hcos : Cospherical (SetLike.coe T) := by
    refine ⟨c, r, ?_⟩
    intro x hx
    have hxT : x ∈ T := by simpa using hx
    exact (Finset.mem_filter.mp (hTsub hxT)).2
  exact hgp4 T hTA hTcard hcos

theorem distanceOutNeighborsAtValue_card_le_three_of_noFourCocircular
    {A : Config n} (hA : Function.Injective A)
    (hgp4 : ∀ T ⊆ Config.toFinset A, T.card = 4 → ¬Cospherical (SetLike.coe T))
    (i : Fin n) (r : ℝ) :
    (DistanceOutNeighborsAtValue A i r).card ≤ 3 := by
  classical
  let S : Finset Point := (Config.toFinset A).filter (fun x ↦ dist x (A i) = r)
  have hcard_le : (DistanceOutNeighborsAtValue A i r).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ A j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, DistanceOutNeighborsAtValue, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      obtain ⟨_hne, hdist⟩ := hj
      change A j ∈ (Config.toFinset A).filter (fun x ↦ dist x (A i) = r)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
        by simpa [dist_comm] using hdist⟩
    · intro _a _ha _b _hb hab
      exact hA hab
  exact hcard_le.trans (fixedDistance_card_le_three_of_noFourCocircular hgp4 (A i) r)

end Esgk

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {n : ℕ}

lemma sum_sub_configCentroid (p : Config n) (hn : 0 < n) :
    ∑ i, (p i - configCentroid p) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, configCentroid, smul_smul,
    mul_inv_cancel₀ hn0, one_smul, sub_self]

lemma sum_sqDistance_eq_centroid (p : Config n) (hn : 0 < n) (i : Fin n) :
    ∑ j, dist (p i) (p j) ^ 2 =
      (n : ℝ) * dist (p i) (configCentroid p) ^ 2 + centroidSquaredMass p := by
  have h := sum_sqDistance_expand (fun j ↦ p j - configCentroid p) i
  rw [sum_sub_configCentroid p hn, inner_zero_right, mul_zero, sub_zero] at h
  simpa only [dist_sub_right, ← dist_eq_norm, centroidSquaredMass] using h

lemma sum_distanceDegreeDeficit (p : Config n) (hn : 0 < n) (i : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
      (3 - ((DistanceOutNeighborsAtValue p i r).card : ℝ)) =
        3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1 := by
  have hdeg := distanceDegreeProfile_sum_eq_pred p i
  have hdegR :
      (∑ r ∈ OrderedDistanceValues p,
        ((DistanceOutNeighborsAtValue p i r).card : ℝ)) = (n : ℝ) - 1 := by
    rw [← Nat.cast_sum, hdeg, Nat.cast_sub (by omega)]
    norm_num
  rw [Finset.sum_sub_distrib, hdegR]
  simp only [Finset.sum_const, nsmul_eq_mul, NumDistancesOrdered]
  ring

lemma sum_weighted_distanceDegreeDeficit (p : Config n) (i : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
      (3 - ((DistanceOutNeighborsAtValue p i r).card : ℝ)) * r ^ 2 =
        3 * (∑ r ∈ OrderedDistanceValues p, r ^ 2) -
          ∑ j, dist (p i) (p j) ^ 2 := by
  rw [sum_sqDistance_eq_sum_outDegree_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _hr
  ring

lemma weighted_distanceDegreeDeficit_le {p : Config n} (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3)
    {B q : ℝ} (hB : 0 ≤ B)
    (hpal : ∀ r ∈ OrderedDistanceValues p, r ^ 2 ≤ B)
    (hq : 3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1 ≤ q)
    (i : Fin n) :
    (∑ r ∈ OrderedDistanceValues p,
      (3 - ((DistanceOutNeighborsAtValue p i r).card : ℝ)) * r ^ 2) ≤ q * B := by
  calc
    _ ≤ ∑ r ∈ OrderedDistanceValues p,
        (3 - ((DistanceOutNeighborsAtValue p i r).card : ℝ)) * B := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left (hpal r hr)
      have hc : ((DistanceOutNeighborsAtValue p i r).card : ℝ) ≤ 3 :=
        by exact_mod_cast hcap i r
      linarith
    _ = (3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1) * B := by
      rw [← Finset.sum_mul, sum_distanceDegreeDeficit p hn i]
    _ ≤ q * B := mul_le_mul_of_nonneg_right hq hB

lemma distanceAnnulusRadiusSq_bounds {p : Config n} (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3) :
    0 ≤ distanceAnnulusRadiusSq p ∧
      ∀ i, dist (p i) (configCentroid p) ^ 2 ≤ distanceAnnulusRadiusSq p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hupper (i : Fin n) :
      dist (p i) (configCentroid p) ^ 2 ≤ distanceAnnulusRadiusSq p := by
    have hdef : 0 ≤ ∑ r ∈ OrderedDistanceValues p,
        (3 - ((DistanceOutNeighborsAtValue p i r).card : ℝ)) * r ^ 2 := by
      apply Finset.sum_nonneg
      intro r _hr
      have hc : ((DistanceOutNeighborsAtValue p i r).card : ℝ) ≤ 3 :=
        by exact_mod_cast hcap i r
      exact mul_nonneg (by linarith) (sq_nonneg r)
    rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn i] at hdef
    unfold distanceAnnulusRadiusSq
    apply (le_div_iff₀ hnR).mpr
    nlinarith
  let i0 : Fin n := ⟨0, hn⟩
  exact ⟨(sq_nonneg _).trans (hupper i0), hupper⟩

lemma distanceAnnulusRadius_bounds {p : Config n} (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3) :
    0 ≤ distanceAnnulusRadius p ∧
      distanceAnnulusRadius p ^ 2 = distanceAnnulusRadiusSq p ∧
        ∀ i, dist (p i) (configCentroid p) ≤ distanceAnnulusRadius p := by
  obtain ⟨hR, hupper⟩ := distanceAnnulusRadiusSq_bounds hn hcap
  have hρ : 0 ≤ distanceAnnulusRadius p := Real.sqrt_nonneg _
  have hsq : distanceAnnulusRadius p ^ 2 = distanceAnnulusRadiusSq p :=
    Real.sq_sqrt hR
  refine ⟨hρ, hsq, ?_⟩
  intro i
  have hd := dist_nonneg (x := p i) (y := configCentroid p)
  have hi := hupper i
  nlinarith

lemma palette_sq_le_four_mul_distanceAnnulusRadiusSq {p : Config n} (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3)
    {r : ℝ} (hr : r ∈ OrderedDistanceValues p) :
    r ^ 2 ≤ 4 * distanceAnnulusRadiusSq p := by
  obtain ⟨hρ, hsq, hupper⟩ := distanceAnnulusRadius_bounds hn hcap
  rw [OrderedDistanceValues, Finset.mem_image] at hr
  obtain ⟨⟨i, j⟩, _hij, hdist⟩ := hr
  have ht := dist_triangle (p i) (configCentroid p) (p j)
  rw [dist_comm (configCentroid p) (p j)] at ht
  have hi := hupper i
  have hj := hupper j
  have hd := dist_nonneg (x := p i) (y := p j)
  have hle : dist (p i) (p j) ≤ 2 * distanceAnnulusRadius p := by linarith
  have hsqle := mul_self_le_mul_self hd hle
  nlinarith [hdist]

theorem centroid_sq_ge_distanceAnnulusRadiusSq_mul_deficit {p : Config n}
    (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3)
    (i : Fin n) :
    distanceAnnulusRadiusSq p *
        (1 - 4 * (3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1) / (n : ℝ)) ≤
      dist (p i) (configCentroid p) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := (distanceAnnulusRadiusSq_bounds hn hcap).1
  have hdef := weighted_distanceDegreeDeficit_le hn hcap
    (B := 4 * distanceAnnulusRadiusSq p) (by positivity)
    (fun _ hr ↦ palette_sq_le_four_mul_distanceAnnulusRadiusSq hn hcap hr) le_rfl i
  rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn i] at hdef
  have hRadius : (n : ℝ) * distanceAnnulusRadiusSq p =
      3 * (∑ r ∈ OrderedDistanceValues p, r ^ 2) - centroidSquaredMass p := by
    unfold distanceAnnulusRadiusSq
    field_simp
  convert (show
      ((n : ℝ) * distanceAnnulusRadiusSq p -
        4 * (3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1) *
          distanceAnnulusRadiusSq p) / (n : ℝ) ≤
      dist (p i) (configCentroid p) ^ 2 from
        (div_le_iff₀ hnR).mpr (by nlinarith)) using 1
  field_simp

theorem distanceAnnulusRadius_pos {p : Config n} (hp : Function.Injective p)
    (hn : 2 ≤ n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3) :
    0 < distanceAnnulusRadius p := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  have hdist : 0 < dist (p i0) (p i1) :=
    dist_pos.mpr (fun h ↦ hi (hp h))
  have hb := (distanceAnnulusRadius_bounds (by omega : 0 < n) hcap).2.2
  have ht := dist_triangle (p i0) (configCentroid p) (p i1)
  rw [dist_comm (configCentroid p) (p i1)] at ht
  have h0 := hb i0
  have h1 := hb i1
  linarith

end Esgk

noncomputable section
namespace Esgk.ShellBalance

def bis (a b r : ℝ) : ℝ := |a^2-b^2| / (2*r)

def line (a b r : ℝ) : ℝ :=
  Real.sqrt ((a^2+b^2)/2-r^2/4-(a^2-b^2)^2/(4*r^2))

def cosine (a r b : ℝ) : ℝ := (a^2+r^2-b^2)/(2*a*r)

def separation (x y : ℝ) (same : Bool) : ℝ :=
  x*y + if same then Real.sqrt ((1-x^2)*(1-y^2)) else -Real.sqrt ((1-x^2)*(1-y^2))

def charge {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ) (z : Fin n)
    (s : Finset (Fin n)) : ℝ :=
  (∑ a ∈ s, (W z a + F z a + H z a - L z a)) -
    (∑ e ∈ s.offDiag, W e.1 e.2) / 2 + Y * s.card * (3 - (s.card : ℝ))

def moment (j : Fin 9) (a r d : ℝ) : ℝ :=
  37542601 / 100000000 * d + (-6187828 / 100000000) * (2*d - (6-d)*r^2) +
    (rowH j * ((3-d)*r^2-d*(1-a^2)) + rowV j * (51/400*d-(3-d)))

end Esgk.ShellBalance
end

namespace Esgk.ShellBalance

noncomputable def yb (x : ℝ) : Nat := min 100 ⌊10 * x / 9⌋₊

noncomputable def lb (x : ℝ) : Nat := min 179 ⌊x⌋₊

theorem yb_le (t : ℝ) : yb t ≤ 100 := min_le_left _ _

theorem lb_lt (t : ℝ) : lb t < 180 :=
  Nat.lt_succ_of_le (min_le_left _ _)

theorem lb_mem {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 180) :
    t ∈ Set.Icc (lb t : ℝ) (lb t + 1) := by
  refine ⟨le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le h.1), ?_⟩
  unfold lb
  rcases le_total 179 ⌊t⌋₊ with hlast | hsmall
  · rw [min_eq_left hlast]
    norm_num
    exact h.2
  · rw [min_eq_right hsmall]
    exact (Nat.lt_floor_add_one t).le

private theorem floor_bound {x : ℝ} {i : Nat} (h : x < (i : ℝ) + 1) : ⌊x⌋₊ ≤ i := by
  apply Nat.le_of_lt_succ
  exact (Nat.floor_lt' (Nat.succ_ne_zero i)).mpr (by simpa using h)

variable {w : Weights}

private theorem symmetric_entries (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 9) (hk : k < 9) (hi : i < 180) :
    w.w j k i = w.w k j i ∧ w.f j k i + w.f k j i = 200000000 := by
  rw [weightsOK, Bool.and_eq_true] at ok
  have h := of_every (of_every ok.2 hj) hk
  rw [Bool.and_eq_true] at h
  have hs := of_every h.1 hi
  simpa only [Bool.and_eq_true, Nat.beq_eq] using hs

theorem weight_symm (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 9) (hk : k < 9) (hi : i < 180) : w.w j k i = w.w k j i :=
  (symmetric_entries ok hj hk hi).1

theorem flow_symm (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 9) (hk : k < 9) (hi : i < 180) : w.f j k i + w.f k j i = 200000000 :=
  (symmetric_entries ok hj hk hi).2

theorem weight_lower (ok : weightsOK w = true) {j k idx : Nat} {t : ℝ}
    (hj : j < 9) (hk : k < 9) (hidx : idx ≤ 179 ∧ (idx = 179 ∨ t < (idx : ℝ) + 1)) :
    w.w j k idx ≤ w.w j k (lb t) := by
  rw [weightsOK, Bool.and_eq_true] at ok
  have h := of_every (of_every ok.2 hj) hk
  rw [Bool.and_eq_true] at h
  have anti : AntitoneOn (w.w j k) (Set.Iic 179) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Iic
    intro i _ _ hi
    exact Nat.le_of_ble_eq_true (of_every h.2 (show i < 179 from hi))
  apply anti (Nat.le_of_lt_succ (lb_lt t)) hidx.1
  rcases hidx.2 with hlast | hlt
  · exact (min_le_left _ _).trans hlast.ge
  · exact (min_le_right _ _).trans (floor_bound hlt)

private theorem y_mono (ok : weightsOK w = true) : MonotoneOn w.y (Set.Iic 100) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro i _ _ hi
  rw [weightsOK, Bool.and_eq_true] at ok
  exact Nat.le_of_ble_eq_true (of_every ok.1 (show i < 100 from hi))

theorem y_upper (ok : weightsOK w = true) {hi : Nat} {t : ℝ}
    (hhi : hi ≤ 100) (ht : 10 * t < 9 * ((hi : ℝ) + 1)) : w.y (yb t) ≤ w.y hi := by
  apply y_mono ok (yb_le t) hhi
  exact (min_le_right _ _).trans (floor_bound (by linarith))

theorem y_lower (ok : weightsOK w = true) {lo : Nat} {t : ℝ}
    (hlo : lo ≤ 100) (ht : 9 * (lo : ℝ) ≤ 10 * t) : w.y lo ≤ w.y (yb t) := by
  apply y_mono ok hlo (yb_le t)
  exact le_min hlo (Nat.le_floor (by linarith))

theorem y_cap (ok : weightsOK w = true) (t : ℝ) : w.y (yb t) ≤ w.y 100 :=
  y_mono ok (yb_le t) (le_refl 100) (yb_le t)

end Esgk.ShellBalance

noncomputable section
namespace Esgk.ShellBalance

theorem cosine_mem {a r b : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b)
    (h1 : a ≤ r+b) (h2 : r ≤ a+b) (h3 : b ≤ a+r) :
    cosine a r b ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd : 0 < 2*a*r := by positivity
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [sq_le_sq₀ hb (show 0 ≤ a+r by positivity) |>.2 h3]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private def dotAt (z p q : Point) : ℝ :=
  (p 0 - z 0) * (q 0 - z 0) + (p 1 - z 1) * (q 1 - z 1)

private def detAt (z p q : Point) : ℝ :=
  (p 0 - z 0) * (q 1 - z 1) - (p 1 - z 1) * (q 0 - z 0)

def side (o z p : Point) : Bool := decide (0 ≤ detAt z o p)

private theorem dist_sq_coords (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem dot_dist (z p q : Point) :
    2 * dotAt z p q = dist z p ^ 2 + dist z q ^ 2 - dist p q ^ 2 := by
  simp only [dotAt, dist_sq_coords]
  ring

private theorem dot_det (o z p q : Point) :
    dotAt z o p * dotAt z o q + detAt z o p * detAt z o q =
      dist z o ^ 2 * dotAt z p q := by
  rw [dist_sq_coords]
  unfold dotAt detAt
  ring

private def transverse (o z p : Point) (s r : ℝ) : ℝ :=
  detAt z o p * s / (dist z o * r)

private theorem cosine_dot (o z p : Point) (s r : ℝ)
    (hs : 0 < s) (ho : 0 < dist z o) (hr : 0 < r) (hp : dist z p * s = r) :
    cosine (dist z o * s) r (dist p o * s) = dotAt z o p * s / (dist z o * r) := by
  unfold cosine
  rw [dist_comm p o]
  field_simp
  rw [← hp]
  linear_combination -(s ^ 2) * dot_dist z o p

private theorem arm_pair (o z p q : Point) (s r : ℝ)
    (hs : 0 < s) (ho : 0 < dist z o) (hr : 0 < r)
    (hp : dist z p * s = r) (hq : dist z q * s = r) :
    cosine (dist z o * s) r (dist p o * s) * cosine (dist z o * s) r (dist q o * s) +
      transverse o z p s r * transverse o z q s r = 1 - (dist p q * s)^2 / (2*r^2) := by
  rw [cosine_dot o z p s r hs ho hr hp, cosine_dot o z q s r hs ho hr hq]
  unfold transverse
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  have h : dotAt z o p * s * (dotAt z o q * s) + detAt z o p * s * (detAt z o q * s) =
      dist z o ^ 2 * dotAt z p q * s ^ 2 := by
    rw [← dot_det]
    ring
  rw [h]
  field_simp
  linear_combination s^2 * dot_dist z p q +
    (dist z p*s + r) * hp + (dist z q*s + r) * hq

private theorem separation_signed (x y u v : ℝ) (hu : 1 - x^2 = u^2) (hv : 1 - y^2 = v^2) :
    separation x y (decide (0 ≤ u) == decide (0 ≤ v)) = x*y + u*v := by
  unfold separation
  rw [hu, hv, ← mul_pow, Real.sqrt_sq_eq_abs]
  by_cases hu' : 0 ≤ u <;> by_cases hv' : 0 ≤ v
  · simp [hu', hv', abs_of_nonneg (mul_nonneg hu' hv')]
  · simp [hu', hv', abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu' (le_of_not_ge hv'))]
  · simp [hu', hv', abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu') hv')]
  · simp [hu', hv', abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (le_of_not_ge hu') (le_of_not_ge hv'))]

theorem arm_chord (o z p q : Point) (s r : ℝ) (hs : 0 < s) (hz : 0 < dist z o * s)
    (hr : 0 < r) (hp : dist z p * s = r) (hq : dist z q * s = r) :
    (dist p q * s)^2 = 2*r^2*(1 - separation (cosine (dist z o * s) r (dist p o * s))
      (cosine (dist z o * s) r (dist q o * s)) (side o z p == side o z q)) := by
  have ho := pos_of_mul_pos_left hz hs.le
  have hunit (t : Point) (ht : dist z t * s = r) :
      1 - cosine (dist z o * s) r (dist t o * s)^2 = transverse o z t s r ^ 2 := by
    have h := arm_pair o z t t s r hs ho hr ht ht
    simp at h
    linarith only [h]
  have hside (t : Point) : side o z t = decide (0 ≤ transverse o z t s r) := by
    simp only [side, transverse, le_div_iff₀ (mul_pos ho hr), zero_mul,
      mul_nonneg_iff_of_pos_right hs]
  rw [hside, hside, separation_signed _ _ _ _ (hunit p hp) (hunit q hq),
    arm_pair o z p q s r hs ho hr hp hq]
  field_simp
  ring

end Esgk.ShellBalance
end

namespace Esgk.ShellBalance
open Finset

theorem small_charge_le {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) (C : ℝ → ℝ)
    (hW : ∀ a b, W a b = W b a) (hs : s.card ≤ 3)
    (h0 : C 0 ≤ 1)
    (h1 : ∀ a ∈ s, C 1 + (W z a + F z a + H z a - L z a) + Y * 2 ≤ 1)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      C 2 + (W z a + F z a + H z a - L z a) + (W z b + F z b + H z b - L z b) -
        W a b + Y * 2 ≤ 1)
    (h3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
      C 3 + (W z a + F z a + H z a - L z a) + (W z b + F z b + H z b - L z b) +
        (W z c + F z c + H z c - L z c) - W a b - W a c - W b c ≤ 1) :
    C s.card + charge W F H L Y z s ≤ 1 := by
  have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcard with hcard | hcard | hcard | hcard
  · rw [card_eq_zero.mp hcard]
    simpa [charge] using h0
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    have hbound := h1 a (by simp)
    simp [charge]
    linarith only [hbound]
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have hoff : ({a, b} : Finset (Fin n)).offDiag = {(a, b), (b, a)} := by
      ext e
      rcases e with ⟨u, v⟩
      simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, huv⟩ <;>
          first | exact False.elim (huv rfl) | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm]
    have hbound := h2 a (by simp) b (by simp) hab
    rw [charge, hcard, hoff]
    simp [sum_insert, hab, hab.symm, hW b a]
    linarith only [hbound]
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    have hoff : ({a, b, c} : Finset (Fin n)).offDiag =
        {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} := by
      ext e
      rcases e with ⟨u, v⟩
      simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, huv⟩ <;>
          first | exact False.elim (huv rfl) | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
    have hbound := h3 a (by simp) b (by simp) c (by simp) hab hac hbc
    rw [charge, hcard, hoff]
    simp [sum_insert, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
      hW b a, hW c a, hW c b]
    linarith only [hbound]

theorem dist_triangle_mem {a b r : ℝ} {j k i : ℕ}
    (ha : a ∈ Set.Icc ((63 : ℝ) + 3 * j) (66 + 3 * j))
    (hb : b ∈ Set.Icc ((63 : ℝ) + 3 * k) (66 + 3 * k))
    (hr : r ∈ Set.Icc (i : ℝ) (i + 1))
    (h1 : a ≤ b + r) (h2 : b ≤ a + r) (h3 : r ≤ a + b) :
    63 + 3 * j ≤ 66 + 3 * k + (i + 1) ∧
    63 + 3 * k ≤ 66 + 3 * j + (i + 1) ∧ i ≤ 132 + 3 * (j + k) := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast ha.1.trans (h1.trans (add_le_add hb.2 hr.2))
  · exact_mod_cast hb.1.trans (h2.trans (add_le_add ha.2 hr.2))
  · have h : (i : ℝ) ≤ 132 + 3 * ((j : ℝ) + k) := by
      linarith only [hr.1, h3, ha.2, hb.2]
    exact_mod_cast h

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open EuclideanGeometry Finset

noncomputable def cellOf (a : ℝ) : Fin 9 :=
  ⟨min ⌊(a - 63) / 3⌋₊ 8, lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

theorem cellOf_mem {a : ℝ} (h : a ∈ Set.Icc (63 : ℝ) 90) :
    a ∈ Set.Icc (63 + 3 * ((cellOf a).val : ℝ)) (66 + 3 * ((cellOf a).val : ℝ)) := by
  have hlo := Nat.floor_le (show 0 ≤ (a - 63) / 3 by linarith only [h.1])
  have hhi := Nat.lt_floor_add_one ((a - 63) / 3)
  constructor
  · have hcell : ((cellOf a).val : ℝ) ≤ (⌊(a - 63) / 3⌋₊ : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    linarith only [hlo, hcell]
  · simp only [cellOf, min_def]
    split
    · linarith only [hhi]
    · norm_num
      exact h.2

theorem scaled_triangle (o z p : Point) {s : ℝ} (hs : 0 < s) :
    dist z o * s ≤ dist p o * s + dist z p * s ∧
    dist p o * s ≤ dist z o * s + dist z p * s ∧
    dist z p * s ≤ dist z o * s + dist p o * s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right (dist_triangle z p o) hs.le
  · rw [add_comm, ← add_mul, dist_comm z p]
    exact mul_le_mul_of_nonneg_right (dist_triangle p z o) hs.le
  · rw [← add_mul, dist_comm p o]
    exact mul_le_mul_of_nonneg_right (dist_triangle z o p) hs.le

theorem shell_facts {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (o : Point) (s : ℝ) (hs : 0 < s)
    (ann : ∀ z, dist (p z) o * s ∈ Set.Icc (63 : ℝ) 90)
    (z : Fin n) (r : ℝ) (hr : r ∈ OrderedDistanceValues p) :
    0 < r*s ∧ r*s ≤ 180 ∧ (DistanceOutNeighborsAtValue p z r).card ≤ 3 ∧
    ∀ a ∈ DistanceOutNeighborsAtValue p z r, dist (p z) (p a) * s = r*s := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hr
  have hne : i ≠ j := (mem_filter.mp hij).2
  refine ⟨mul_pos (dist_pos.mpr (hp.ne hne)) hs, ?_,
    distanceOutNeighborsAtValue_card_le_three hp hgp z _, ?_⟩
  · exact (scaled_triangle o (p i) (p j) hs).2.2.trans
      (by linarith only [(ann i).2, (ann j).2])
  · intro a ha
    exact congrArg (· * s) (mem_filter.mp ha).2.2

end Esgk.ShellBalance

noncomputable section
namespace Esgk.ShellBalance

variable {n : ℕ}

def rad (p : Config n) (o : Point) (s : ℝ) (a : Fin n) := dist (p a) o * s

def len (p : Config n) (s : ℝ) (a b : Fin n) := dist (p a) (p b) * s

def binOf (p : Config n) (o : Point) (s : ℝ) (a : Fin n) := (cellOf (rad p o s a)).val

def priceW (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.w (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) / 100000000

def priceF (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.f (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) / 100000000 - 1

def priceH (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.y (yb (bis (rad p o s a) (rad p o s b) (len p s a b))) : ℝ) / 100000000

def priceL (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.y (yb (line (rad p o s a) (rad p o s b) (len p s a b))) : ℝ) / 100000000

def priceY (w : Weights) : ℝ := (w.y 100 : ℝ) / 100000000

def price (w : Weights) (p : Config n) (o : Point) (s : ℝ) (z : Fin n) (r : ℝ) :=
  charge (priceW w p o s) (priceF w p o s) (priceH w p o s) (priceL w p o s)
    (priceY w) z (DistanceOutNeighborsAtValue p z r)

end Esgk.ShellBalance
end

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {α : Type*}

theorem collinear_subset_perpBisector {a b : Point} {s : Set Point}
    [Finite s] (hab : a ≠ b) (hs : s ⊆ (AffineSubspace.perpBisector a b : Set Point)) :
    Collinear ℝ s := by
  classical
  haveI : FiniteDimensional ℝ (vectorSpan ℝ s) :=
    finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite s)
  rw [collinear_iff_finrank_le_one]
  have hspan_le : vectorSpan ℝ s ≤ (AffineSubspace.perpBisector a b).direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hs)
  have hdir : Module.finrank ℝ (AffineSubspace.perpBisector a b).direction ≤ 1 := by
    rw [AffineSubspace.direction_perpBisector]
    have hv : b -ᵥ a ≠ (0 : Point) := vsub_ne_zero.mpr (Ne.symm hab)
    letI : Fact (Module.finrank ℝ Point = 1 + 1) := ⟨by simp [Point]⟩
    have hfin : Module.finrank ℝ (↥(ℝ ∙ (b -ᵥ a))ᗮ) = 1 := by
      simpa using
        (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := Point) (n := 1) hv)
    rw [hfin]
  exact (Submodule.finrank_mono hspan_le).trans hdir

theorem equidistantWitnesses_card_le_two_of_nonTrilinear {P : Finset Point} {a b : Point}
    (hgp3 : NonTrilinear (P : Set Point)) (hab : a ≠ b) :
    (EquidistantWitnesses P a b).card ≤ 2 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := EquidistantWitnesses P a b) (n := 3) (by omega)
  have hTP : T ⊆ P := hTsub.trans (Finset.filter_subset _ _)
  rw [Finset.card_eq_three] at hTcard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hTcard
  have hxT : x ∈ ({x, y, z} : Finset Point) := by simp
  have hyT : y ∈ ({x, y, z} : Finset Point) := by simp
  have hzT : z ∈ ({x, y, z} : Finset Point) := by simp
  have hxP : x ∈ (P : Set Point) := by exact hTP hxT
  have hyP : y ∈ (P : Set Point) := by exact hTP hyT
  have hzP : z ∈ (P : Set Point) := by exact hTP hzT
  have hxw : dist x a = dist x b := by
    have hx := hTsub hxT
    simpa [EquidistantWitnesses] using (Finset.mem_filter.mp hx).2
  have hyw : dist y a = dist y b := by
    have hy := hTsub hyT
    simpa [EquidistantWitnesses] using (Finset.mem_filter.mp hy).2
  have hzw : dist z a = dist z b := by
    have hz := hTsub hzT
    simpa [EquidistantWitnesses] using (Finset.mem_filter.mp hz).2
  have hcol : Collinear ℝ ({x, y, z} : Set Point) := by
    apply collinear_subset_perpBisector (a := a) (b := b) hab
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hxw
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hyw
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hzw
  exact (hgp3 hxP hyP hzP hxy hyz hxz) hcol

lemma indexedEquidistantWitnesses_card_le_pointWitnesses
    {n : ℕ} {p : Config n} (hp : Function.Injective p) (i j : Fin n) :
    (IndexedEquidistantWitnesses p i j).card ≤
      (EquidistantWitnesses (Config.toFinset p) (p i) (p j)).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun x => p x) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, IndexedEquidistantWitnesses,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, EquidistantWitnesses, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hx⟩
  · intro a _ha b _hb hab
    exact hp hab

theorem indexedEquidistantWitnesses_card_le_two_of_nonTrilinear
    {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp3 : NonTrilinear (Config.toFinset p : Set Point)) {i j : Fin n}
    (hij : i ≠ j) :
    (IndexedEquidistantWitnesses p i j).card ≤ 2 :=
  (indexedEquidistantWitnesses_card_le_pointWitnesses hp i j).trans
    (equidistantWitnesses_card_le_two_of_nonTrilinear hgp3 (hp.ne hij))

end Esgk

namespace Esgk
open EuclideanGeometry
open scoped BigOperators

variable {n : ℕ}

lemma point_dist_sq_coordinates (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

end Esgk

namespace Esgk.ShellBalance

private theorem radicand_eq (o a b : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) :
    ((dist a o * s) ^ 2 + (dist b o * s) ^ 2) / 2 - (dist a b * s) ^ 2 / 4 -
        ((dist a o * s) ^ 2 - (dist b o * s) ^ 2) ^ 2 / (4 * (dist a b * s) ^ 2) =
      ((a 0 - o 0) * (a 1 - b 1) - (a 1 - o 1) * (a 0 - b 0)) ^ 2 * s ^ 2 /
        dist a b ^ 2 := by
  have hd := sq_pos_of_pos (dist_pos.mpr hab)
  simp only [mul_pow, point_dist_sq_coordinates] at hd ⊢
  field_simp
  ring

theorem line_sq (o a b : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) :
    line (dist a o * s) (dist b o * s) (dist a b * s) ^ 2 =
      ((dist a o * s) ^ 2 + (dist b o * s) ^ 2) / 2 - (dist a b * s) ^ 2 / 4 -
        ((dist a o * s) ^ 2 - (dist b o * s) ^ 2) ^ 2 / (4 * (dist a b * s) ^ 2) := by
  unfold line
  apply Real.sq_sqrt
  rw [radicand_eq o a b s hs hab]
  positivity

private theorem orthogonal_sq (x y p q d e : ℝ) (h : p * d + q * e = 0) :
    (x * p + y * q) ^ 2 * (d ^ 2 + e ^ 2) =
      (x * e - y * d) ^ 2 * (p ^ 2 + q ^ 2) := by
  linear_combination
    (2 * (x * p + y * q) * (x * d + y * e) - (x ^ 2 + y ^ 2) * (p * d + q * e)) * h

theorem bis_eq_line (o a b u v : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) (huv : u ≠ v)
    (hu : dist u a = dist u b) (hv : dist v a = dist v b) :
    bis (dist a o * s) (dist b o * s) (dist a b * s) =
      line (dist u o * s) (dist v o * s) (dist u v * s) := by
  have hu₂ : dist u a ^ 2 = dist u b ^ 2 := by rw [hu]
  have hv₂ : dist v a ^ 2 = dist v b ^ 2 := by rw [hv]
  simp only [point_dist_sq_coordinates] at hu₂ hv₂
  have hperp : (a 0 - b 0) * (u 0 - v 0) + (a 1 - b 1) * (u 1 - v 1) = 0 := by
    linear_combination (hv₂ - hu₂) / 2
  have hdiff : (dist a o * s) ^ 2 - (dist b o * s) ^ 2 =
      2 * ((u 0 - o 0) * (a 0 - b 0) + (u 1 - o 1) * (a 1 - b 1)) * s ^ 2 := by
    simp only [mul_pow, point_dist_sq_coordinates]
    linear_combination s ^ 2 * hu₂
  have hd := dist_pos.mpr hab
  have hr := dist_pos.mpr huv
  apply (pow_left_inj₀ (by unfold bis; positivity) (by unfold line; positivity) two_ne_zero).mp
  rw [line_sq o u v s hs huv, radicand_eq o u v s hs huv, bis, div_pow, sq_abs, hdiff]
  field_simp
  simp only [point_dist_sq_coordinates]
  linear_combination orthogonal_sq (u 0 - o 0) (u 1 - o 1) _ _ _ _ hperp

end Esgk.ShellBalance

namespace Esgk
open EuclideanGeometry

private lemma eq_or_eq_of_dist_eq_of_dist_eq {a b z z' x : Point} (hzz : z ≠ z') (hab : a ≠ b)
    (h1 : dist z a = dist z b) (h2 : dist z' a = dist z' b)
    (hx1 : dist z x = dist z a) (hx2 : dist z' x = dist z' a) : x = a ∨ x = b := by
  have hd : Module.finrank ℝ Point = 2 := finrank_euclideanSpace_fin
  refine eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hzz hab (r₁ := dist a z)
    (r₂ := dist a z') rfl ?_ ?_ rfl ?_ ?_
  · rw [dist_comm b z, ← h1, dist_comm]
  · rw [dist_comm x z, hx1, dist_comm]
  · rw [dist_comm b z', ← h2, dist_comm]
  · rw [dist_comm x z', hx2, dist_comm]

private lemma dist_eq_of_sq_eq {x y w v : Point} (h : dist x y ^ 2 = dist w v ^ 2) :
    dist x y = dist w v :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

private lemma coord_eq_of_dist_eq {z a b : Point} (h : dist z a = dist z b) :
    (z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2 = (z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2 := by
  have h2 : dist z a ^ 2 = dist z b ^ 2 := by rw [h]
  simpa only [point_dist_sq_coordinates] using h2

theorem eq_or_swap_of_common_bisector_points {P : Finset Point} (hgp : InGeneralPosition P)
    {a b a' b' z z' : Point} (ha : a ∈ P) (hb : b ∈ P) (ha' : a' ∈ P) (hb' : b' ∈ P)
    (hab : a ≠ b) (hab' : a' ≠ b') (hzz : z ≠ z')
    (h1 : dist z a = dist z b) (h2 : dist z' a = dist z' b)
    (h3 : dist z a' = dist z b') (h4 : dist z' a' = dist z' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by

  by_cases haa' : a = a'
  · subst haa'
    rcases eq_or_eq_of_dist_eq_of_dist_eq hzz hab h1 h2 h3.symm h4.symm with h | h
    · exact absurd h.symm hab'
    · exact Or.inl ⟨rfl, h.symm⟩
  by_cases hab'' : a = b'
  · subst hab''
    rcases eq_or_eq_of_dist_eq_of_dist_eq hzz hab h1 h2 h3 h4 with h | h
    · exact absurd h hab'
    · exact Or.inr ⟨rfl, h.symm⟩
  by_cases hba' : b = a'
  · subst hba'
    rcases eq_or_eq_of_dist_eq_of_dist_eq hzz hab h1 h2 (h3.symm.trans h1.symm)
        (h4.symm.trans h2.symm) with h | h
    · exact Or.inr ⟨h.symm, rfl⟩
    · exact absurd h.symm hab'
  by_cases hbb' : b = b'
  · subst hbb'
    rcases eq_or_eq_of_dist_eq_of_dist_eq hzz hab h1 h2 (h3.trans h1.symm)
        (h4.trans h2.symm) with h | h
    · exact Or.inl ⟨h.symm, rfl⟩
    · exact absurd h hab'

  exfalso
  have h1c := coord_eq_of_dist_eq h1
  have h2c := coord_eq_of_dist_eq h2
  have h3c := coord_eq_of_dist_eq h3
  have h4c := coord_eq_of_dist_eq h4
  by_cases hδ : (z' 0 - z 0) * (a' 0 - a 0) + (z' 1 - z 1) * (a' 1 - a 1) = 0
  · -- `a, b, a'` lie on the line through `a` orthogonal to `e = z' - z`.
    have hq : a - (z' - z) ≠ a + (z' - z) := by
      intro h
      apply hzz
      have h0 := congrArg (fun v : Point ↦ v 0) h
      have h1' := congrArg (fun v : Point ↦ v 1) h
      simp at h0 h1'
      ext i; fin_cases i <;> simp <;> linarith
    have hmem : ∀ y : Point,
        (z' 0 - z 0) * (y 0 - a 0) + (z' 1 - z 1) * (y 1 - a 1) = 0 →
          y ∈ (AffineSubspace.perpBisector (a - (z' - z)) (a + (z' - z)) : Set Point) := by
      intro y hy
      rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
      apply dist_eq_of_sq_eq
      simp only [point_dist_sq_coordinates, PiLp.add_apply, PiLp.sub_apply]
      linear_combination 4 * hy
    have hcol : Collinear ℝ ({a, b, a'} : Set Point) := by
      apply collinear_subset_perpBisector hq
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hmem _ (by ring)
      · exact hmem _ (by linear_combination (h2c - h1c) / 2)
      · exact hmem _ hδ
    exact hgp.1 ha hb ha' hab hba' haa' hcol
  · -- The point `x = z + t e` with `|xa| = |xa'|` is equidistant from all four points.
    obtain ⟨t, ht⟩ : ∃ t : ℝ,
        2 * t * ((z' 0 - z 0) * (a' 0 - a 0) + (z' 1 - z 1) * (a' 1 - a 1)) =
          ((z 0 - a' 0) ^ 2 + (z 1 - a' 1) ^ 2) - ((z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2) :=
      ⟨(((z 0 - a' 0) ^ 2 + (z 1 - a' 1) ^ 2) - ((z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2)) /
        (2 * ((z' 0 - z 0) * (a' 0 - a 0) + (z' 1 - z 1) * (a' 1 - a 1))), by field_simp⟩
    obtain ⟨x, hx⟩ : ∃ x : Point, x = z + t • (z' - z) := ⟨_, rfl⟩
    have hcoord : ∀ y : Point, dist y x ^ 2 =
        (y 0 - (z 0 + t * (z' 0 - z 0))) ^ 2 + (y 1 - (z 1 + t * (z' 1 - z 1))) ^ 2 := by
      intro y
      simp only [hx, point_dist_sq_coordinates, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
    have hb_x : dist b x = dist a x := by
      apply dist_eq_of_sq_eq
      rw [hcoord, hcoord]
      linear_combination (t - 1) * h1c - t * h2c
    have ha'_x : dist a' x = dist a x := by
      apply dist_eq_of_sq_eq
      rw [hcoord, hcoord]
      linear_combination (-1 : ℝ) * ht
    have hb'_x : dist b' x = dist a x := by
      rw [← ha'_x]
      apply dist_eq_of_sq_eq
      rw [hcoord, hcoord]
      linear_combination (t - 1) * h3c - t * h4c
    have hT : ({a, b, a', b'} : Finset Point) ⊆ P := by
      simp [Finset.insert_subset_iff, ha, hb, ha', hb']
    have hcard : ({a, b, a', b'} : Finset Point).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, haa', hab'']),
        Finset.card_insert_of_notMem (by simp [hba', hbb']), Finset.card_pair hab']
    refine hgp.2 _ hT hcard ⟨x, dist a x, fun y hy ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · exact hb_x
    · exact ha'_x
    · exact hb'_x

end Esgk

namespace Esgk.ShellBalance
open EuclideanGeometry Finset

variable {n : ℕ}

private lemma palette_mem (p : Config n) {a b : Fin n} (hne : a ≠ b) :
    dist (p a) (p b) ∈ OrderedDistanceValues p :=
  mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩, rfl⟩

private lemma sum_arms (p : Config n) (f : Fin n → Fin n → ℝ) :
    (∑ z, ∑ r ∈ OrderedDistanceValues p, ∑ a ∈ DistanceOutNeighborsAtValue p z r, f z a) =
      ∑ e ∈ (univ : Finset (Fin n)).offDiag, f e.1 e.2 := by
  have hoff : (univ : Finset (Fin n)).offDiag =
      univ.filter (fun e : Fin n × Fin n ↦ e.1 ≠ e.2) := by
    ext e
    simp
  rw [hoff, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro z _
  rw [← sum_filter]
  have maps : ∀ a ∈ univ.filter (fun a ↦ z ≠ a),
      dist (p z) (p a) ∈ OrderedDistanceValues p :=
    fun _ h ↦ palette_mem p (mem_filter.mp h).2
  simpa only [DistanceOutNeighborsAtValue, filter_filter] using
    sum_fiberwise_of_maps_to (g := fun a ↦ dist (p z) (p a)) maps (f z)

private lemma witness_ne {p : Config n} (hp : Function.Injective p) {a b z : Fin n}
    (hab : a ≠ b) (h : dist (p z) (p a) = dist (p z) (p b)) : z ≠ a := by
  rintro rfl
  rw [dist_self] at h
  exact hab (hp (dist_eq_zero.mp h.symm))

private lemma sum_bases {p : Config n} (hp : Function.Injective p) (f : Fin n → Fin n → ℝ) :
    (∑ z, ∑ r ∈ OrderedDistanceValues p,
      ∑ e ∈ (DistanceOutNeighborsAtValue p z r).offDiag, f e.1 e.2) =
      ∑ e ∈ (univ : Finset (Fin n)).offDiag,
        ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ) * f e.1 e.2 := by
  let E := (univ : Finset (Fin n)).offDiag
  let bases := fun z ↦ E.filter (fun e ↦ dist (p z) (p e.1) = dist (p z) (p e.2))
  have row (z : Fin n) :
      (∑ r ∈ OrderedDistanceValues p,
        ∑ e ∈ (DistanceOutNeighborsAtValue p z r).offDiag, f e.1 e.2) =
        ∑ e ∈ bases z, f e.1 e.2 := by
    have maps : ∀ e ∈ bases z, dist (p z) (p e.1) ∈ OrderedDistanceValues p := by
      intro e he
      obtain ⟨he, h⟩ := mem_filter.mp he
      exact palette_mem p (witness_ne hp (mem_offDiag.mp he).2.2 h)
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to
      (g := fun e : Fin n × Fin n ↦ dist (p z) (p e.1)) maps (fun e ↦ f e.1 e.2))
    refine sum_congr rfl fun r _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [bases, E, mem_filter, mem_offDiag, DistanceOutNeighborsAtValue, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h₁⟩, ⟨_, h₂⟩, hne⟩
      exact ⟨⟨hne, h₁.trans h₂.symm⟩, h₁⟩
    · rintro ⟨⟨hne, h⟩, hr⟩
      exact ⟨⟨witness_ne hp hne h, hr⟩, ⟨witness_ne hp hne.symm h.symm, h.symm.trans hr⟩, hne⟩
  simp_rw [row, bases, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

private lemma oriented_pair (p : Config n) (e : Fin n × Fin n) :
    ∃ w : Fin n × Fin n, (IndexedEquidistantWitnesses p e.1 e.2).card = 2 →
      w.1 ≠ w.2 ∧ (e.1 < e.2 ↔ w.1 < w.2) ∧
      dist (p w.1) (p e.1) = dist (p w.1) (p e.2) ∧
      dist (p w.2) (p e.1) = dist (p w.2) (p e.2) := by
  by_cases h : (IndexedEquidistantWitnesses p e.1 e.2).card = 2
  · obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp h
    have hu : dist (p u) (p e.1) = dist (p u) (p e.2) := by
      have hu : u ∈ IndexedEquidistantWitnesses p e.1 e.2 := by simp [hpair]
      exact (mem_filter.mp hu).2
    have hv : dist (p v) (p e.1) = dist (p v) (p e.2) := by
      have hv : v ∈ IndexedEquidistantWitnesses p e.1 e.2 := by simp [hpair]
      exact (mem_filter.mp hv).2
    by_cases hor : (e.1 < e.2 ↔ u < v)
    · exact ⟨(u, v), fun _ ↦ ⟨huv, hor, hu, hv⟩⟩
    · refine ⟨(v, u), fun _ ↦ ⟨huv.symm, ?_, hv, hu⟩⟩
      change e.1 < e.2 ↔ v < u
      have hlt : v < u ↔ ¬u < v :=
        ⟨fun h ↦ not_lt.mpr h.le, fun h ↦ lt_of_le_of_ne (not_lt.mp h) huv.symm⟩
      rw [hlt]
      tauto
  · exact ⟨e, fun h' ↦ (h h').elim⟩

private lemma ordered_pair_balance {n : ℕ} {p : Config n}
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (W H L : Fin n → Fin n → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hW : ∀ a b, 0 ≤ W a b)
    (hH : ∀ a b, 0 ≤ H a b) (hL : ∀ a b, L a b ≤ Y)
    (matchHL : ∀ a b u v, a ≠ b → u ≠ v →
      dist (p u) (p a) = dist (p u) (p b) →
      dist (p v) (p a) = dist (p v) (p b) → H a b = L u v) :
    0 ≤ ∑ e ∈ (univ : Finset (Fin n)).offDiag,
      (2 * (W e.1 e.2 + H e.1 e.2 - L e.1 e.2) -
        ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ) * W e.1 e.2 +
        2 * Y * (2 - ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ))) := by
  let E := (univ : Finset (Fin n)).offDiag
  let D := E.filter (fun e ↦ (IndexedEquidistantWitnesses p e.1 e.2).card = 2)
  choose κ hw using oriented_pair p
  have edge {e : Fin n × Fin n} (he : e ∈ D) : e.1 ≠ e.2 :=
    (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have mem (a : Fin n) : p a ∈ Config.toFinset p := mem_image.mpr ⟨a, mem_univ _, rfl⟩
  refine pair_balance E D κ (fun e ↦ (IndexedEquidistantWitnesses p e.1 e.2).card)
    (fun e ↦ H e.1 e.2) (fun e ↦ L e.1 e.2) (fun e ↦ W e.1 e.2) Y
    (filter_subset _ _) ?_ ?_ ?_ ?_ ?_ hY (fun _ _ ↦ hH _ _)
    (fun _ _ ↦ hL _ _) (fun _ _ ↦ hW _ _)
  · intro e he
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (hw e (mem_filter.mp he).2).1⟩
  · intro e he e' he' hκ
    obtain ⟨hne, hor, ha, hb⟩ := hw e (mem_filter.mp he).2
    obtain ⟨_, hor', ha', hb'⟩ := hw e' (mem_filter.mp he').2
    rw [← hκ] at hor' ha' hb'
    rcases eq_or_swap_of_common_bisector_points hgp (mem e.1) (mem e.2)
        (mem e'.1) (mem e'.2) (hp.ne (edge he)) (hp.ne (edge he')) (hp.ne hne)
        ha hb ha' hb' with h | h
    · exact Prod.ext (hp h.1) (hp h.2)
    · exfalso
      rw [← hp h.1, ← hp h.2] at hor'
      rcases lt_or_gt_of_ne (edge he) with hlt | hgt
      · exact lt_asymm hlt (hor'.mpr (hor.mp hlt))
      · exact lt_asymm hgt (hor.mpr (hor'.mp hgt))
  · intro e he
    obtain ⟨hne, _, ha, hb⟩ := hw e (mem_filter.mp he).2
    exact matchHL _ _ _ _ (edge he) hne ha hb
  · intro e he
    exact_mod_cast (mem_filter.mp he).2
  · intro e he hd
    have hne : (IndexedEquidistantWitnesses p e.1 e.2).card ≠ 2 :=
      fun h ↦ hd (mem_filter.mpr ⟨he, h⟩)
    have hle := indexedEquidistantWitnesses_card_le_two_of_nonTrilinear hp hgp.1
      (mem_offDiag.mp he).2.2
    exact_mod_cast (show (IndexedEquidistantWitnesses p e.1 e.2).card ≤ 1 by omega)

private lemma sum_antisymm (F : Fin n → Fin n → ℝ) (hF : ∀ a b, F a b = -F b a) :
    ∑ e ∈ (univ : Finset (Fin n)).offDiag, F e.1 e.2 = 0 := by
  let E := (univ : Finset (Fin n)).offDiag
  have swap {e : Fin n × Fin n} (he : e ∈ E) : e.swap ∈ E :=
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp he).2.2.symm⟩
  have h : ∑ e ∈ E, F e.1 e.2 = -(∑ e ∈ E, F e.1 e.2) := by
    rw [← sum_neg_distrib]
    exact sum_bij (fun e _ ↦ e.swap) (fun _ he ↦ swap he)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun e he ↦ ⟨e.swap, swap he, rfl⟩) (fun e _ ↦ hF _ _)
  change ∑ e ∈ E, F e.1 e.2 = 0
  linarith

private lemma double_charge (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) :
    2 * charge W F H L Y z s =
      (∑ a ∈ s, (2 * (W z a + F z a + H z a - L z a) + 4 * Y)) -
        ∑ e ∈ s.offDiag, (W e.1 e.2 + 2 * Y) := by
  have hcard : s.card ≤ s.card * s.card := Nat.le_mul_self _
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    offDiag_card, Nat.cast_sub hcard, Nat.cast_mul]
  ring

theorem sum_charge_nonneg {n : ℕ} {p : Config n}
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (W F H L : Fin n → Fin n → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hW : ∀ a b, 0 ≤ W a b) (hF : ∀ a b, F a b = -F b a)
    (hH : ∀ a b, 0 ≤ H a b) (hL : ∀ a b, L a b ≤ Y)
    (matchHL : ∀ a b u v, a ≠ b → u ≠ v →
      dist (p u) (p a) = dist (p u) (p b) →
      dist (p v) (p a) = dist (p v) (p b) → H a b = L u v) :
    0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p,
      charge W F H L Y z (DistanceOutNeighborsAtValue p z r) := by
  suffices h : 0 ≤ 2 * (∑ z, ∑ r ∈ OrderedDistanceValues p,
      charge W F H L Y z (DistanceOutNeighborsAtValue p z r)) by linarith
  simp_rw [mul_sum, double_charge, sum_sub_distrib]
  rw [sum_arms p (fun z a ↦ 2 * (W z a + F z a + H z a - L z a) + 4 * Y),
    sum_bases hp (fun a b ↦ W a b + 2 * Y), ← sum_sub_distrib]
  have bound := ordered_pair_balance hp hgp W H L Y hY hW hH hL matchHL
  have hFsum := sum_antisymm F hF
  have h := add_nonneg bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hFsum.ge)
  rw [mul_sum, ← sum_add_distrib] at h
  refine le_trans h (sum_le_sum ?_)
  intro e _
  exact le_of_eq (by ring)

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open EuclideanGeometry

variable {n : ℕ} {w : Weights}

private lemma bin_lt (p : Config n) (o : Point) (s : ℝ) (a : Fin n) :
    binOf p o s a < 9 := (cellOf (rad p o s a)).isLt

private lemma len_swap (p : Config n) (s : ℝ) (a b : Fin n) :
    len p s b a = len p s a b := by
  unfold len
  rw [dist_comm (p b)]

theorem priceW_symm (ok : weightsOK w = true) (p : Config n) (o : Point) (s : ℝ)
    (a b : Fin n) : priceW w p o s a b = priceW w p o s b a := by
  unfold priceW
  rw [len_swap p s a b, weight_symm ok (bin_lt p o s a) (bin_lt p o s b) (lb_lt (len p s a b))]

private lemma priceF_antisymm (ok : weightsOK w = true) (p : Config n) (o : Point) (s : ℝ)
    (a b : Fin n) : priceF w p o s a b = -priceF w p o s b a := by
  have h : (w.f (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) +
      (w.f (binOf p o s b) (binOf p o s a) (lb (len p s a b)) : ℝ) = 200000000 := by
    exact_mod_cast flow_symm ok (bin_lt p o s a) (bin_lt p o s b) (lb_lt (len p s a b))
  unfold priceF
  rw [len_swap p s a b]
  linarith only [h]

theorem price_sum {n : ℕ} {p : Config n} {w : Weights}
    (ok : weightsOK w = true) (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (o : Point) (s : ℝ) (hs : 0 < s) :
    0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, price w p o s z r := by
  refine sum_charge_nonneg hp hgp (priceW w p o s) (priceF w p o s)
    (priceH w p o s) (priceL w p o s) (priceY w) ?_ ?_ (priceF_antisymm ok p o s) ?_ ?_ ?_
  · unfold priceY
    positivity
  · intro a b
    unfold priceW
    positivity
  · intro a b
    unfold priceH
    positivity
  · intro a b
    unfold priceL priceY
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (y_cap ok _)) (by norm_num)
  · intro a b u v hab huv hu hv
    unfold priceH priceL rad len
    rw [bis_eq_line o _ _ _ _ s hs (hp.ne hab) (hp.ne huv) hu hv]

end Esgk.ShellBalance

noncomputable section
namespace Esgk.ShellBalance

def cosCorner (a r b U : ℝ) : Prop :=
  a^2 + r^2 - b^2 ≤ 2*a*r*U

def cosEdge (u t0 t1 b L : ℝ) : Prop :=
  2*u*t0*L ≤ u^2 + t0^2 - b^2 ∧
  2*u*t1*L ≤ u^2 + t1^2 - b^2 ∧
  (t0 ≤ u*L → u*L ≤ t1 → (u*L)^2 ≤ u^2 - b^2)

private theorem cosCorner.swap {a r b U : ℝ} (h : cosCorner a r b U) :
    cosCorner r a b U := by
  unfold cosCorner at *
  linarith only [h]

private theorem cosCorner.between {u t0 t t1 b U : ℝ}
    (h0 : cosCorner u t0 b U) (h1 : cosCorner u t1 b U)
    (ht : t0 ≤ t) (ht' : t ≤ t1) : cosCorner u t b U := by
  unfold cosCorner at *
  rcases le_total t (u*U) with h | h
  · have hh : 0 ≤ (t-t0)*(2*u*U-t-t0) :=
      mul_nonneg (sub_nonneg.mpr ht) (by linarith only [h, ht])
    linarith only [h0, hh]
  · have hh : 0 ≤ (t1-t)*(t1+t-2*u*U) :=
      mul_nonneg (sub_nonneg.mpr ht') (by linarith only [h, ht'])
    linarith only [h1, hh]

theorem cosine_le_of_corners {a0 a a1 r0 r r1 b0 b U : ℝ}
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha' : a ≤ a1)
    (hr0 : 0 < r0) (hr : r0 ≤ r) (hr' : r ≤ r1)
    (hb0 : 0 ≤ b0) (hb : b0 ≤ b)
    (h00 : cosCorner a0 r0 b0 U) (h01 : cosCorner a0 r1 b0 U)
    (h10 : cosCorner a1 r0 b0 U) (h11 : cosCorner a1 r1 b0 U) :
    cosine a r b ≤ U := by
  have h : cosCorner a r b0 U :=
    ((h00.between h01 hr hr').swap.between (h10.between h11 hr hr').swap ha ha').swap
  have hd : 0 < 2*a*r := mul_pos (mul_pos (by norm_num) (ha0.trans_le ha)) (hr0.trans_le hr)
  unfold cosine
  apply (div_le_iff₀ hd).mpr
  unfold cosCorner at h
  linarith only [h, pow_le_pow_left₀ hb0 hb 2]

private theorem cosEdge.between {u t0 t t1 b L : ℝ}
    (h : cosEdge u t0 t1 b L) (ht : t0 ≤ t) (ht' : t ≤ t1) :
    2*u*t*L ≤ u^2 + t^2 - b^2 := by
  rcases h with ⟨h0, h1, hv⟩
  rcases le_total t0 (u*L) with hl | hl
  · rcases le_total (u*L) t1 with hr | hr
    · linarith only [hv hl hr, sq_nonneg (t-u*L)]
    · have hh : 0 ≤ (t1-t)*(2*u*L-t-t1) :=
        mul_nonneg (sub_nonneg.mpr ht') (by linarith only [hr, ht'])
      linarith only [h1, hh]
  · have hh : 0 ≤ (t-t0)*(t+t0-2*u*L) :=
      mul_nonneg (sub_nonneg.mpr ht) (by linarith only [hl, ht])
    linarith only [h0, hh]

private theorem cosEdge.scale {u0 u t0 t t1 b L : ℝ}
    (h : cosEdge u0 t0 t1 b L) (hu0 : 0 < u0) (hu : u0 ≤ u)
    (ht0 : 0 < t) (ht : t ≤ t1) (hc : t0*u ≤ u0*t) :
    2*u*t*L ≤ u^2 + t^2 - b^2 := by
  have hup := hu0.trans_le hu
  let s := u0/u
  have hs : 0 < s := div_pos hu0 hup
  have hs' : s ≤ 1 := (div_le_one hup).mpr hu
  have hsu : s*u = u0 := div_mul_cancel₀ _ hup.ne'
  have hlow : t0 ≤ s*t := by
    apply (mul_le_mul_iff_left₀ hup).mp
    calc
      t0*u ≤ u0*t := hc
      _ = (s*t)*u := by rw [← hsu]; ring
  have hhigh : s*t ≤ t1 := (mul_le_of_le_one_left ht0.le hs').trans ht
  have he := h.between hlow hhigh
  rw [← hsu] at he
  have hb : s^2*b^2 ≤ b^2 :=
    mul_le_of_le_one_left (sq_nonneg b) (pow_le_one₀ hs.le hs')
  apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
  linarith only [he, hb]

theorem le_cosine_of_edges {a0 a a1 r0 r r1 b b1 L : ℝ}
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha' : a ≤ a1)
    (hr0 : 0 < r0) (hr : r0 ≤ r) (hr' : r ≤ r1)
    (hb0 : 0 ≤ b) (hb : b ≤ b1)
    (haedge : cosEdge a0 r0 r1 b1 L) (hredge : cosEdge r0 a0 a1 b1 L) :
    L ≤ cosine a r b := by
  have hap := ha0.trans_le ha
  have hrp := hr0.trans_le hr
  have hd : 0 < 2*a*r := mul_pos (mul_pos (by norm_num) hap) hrp
  unfold cosine
  apply (le_div_iff₀ hd).mpr
  have hbb := pow_le_pow_left₀ hb0 hb 2
  rcases le_total (r0*a) (a0*r) with hc | hc
  · linarith only [haedge.scale ha0 ha hrp hr' hc, hbb]
  · linarith only [hredge.scale hr0 hr hap ha' hc, hbb]

end Esgk.ShellBalance
end

namespace Esgk.ShellBalance

private theorem upperCorner_sound {u t b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : upperCorner u t b n d = true) :
    cosCorner u t b (((n : ℝ)-d)/d) := by
  simp only [upperCorner, decide_eq_true_eq] at ok
  have h : ((u : ℝ)+t)^2*d ≤ (b : ℝ)^2*d + 2*(u : ℝ)*t*n := by exact_mod_cast ok
  unfold cosCorner
  field_simp
  linarith only [h]

private theorem lowerCorner_sound {u t b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : lowerCorner u t b n d = true) :
    2*(u : ℝ)*t*(((n : ℝ)-d)/d) ≤ (u : ℝ)^2 + (t : ℝ)^2 - (b : ℝ)^2 := by
  simp only [lowerCorner, decide_eq_true_eq] at ok
  have h : (b : ℝ)^2*d + 2*(u : ℝ)*t*n ≤ ((u : ℝ)+t)^2*d := by exact_mod_cast ok
  field_simp
  linarith only [h]

private theorem lowerEdge_sound {u t0 t1 b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : lowerEdge u t0 t1 b n d = true) :
    cosEdge u t0 t1 b (((n : ℝ)-d)/d) := by
  simp only [lowerEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  refine ⟨lowerCorner_sound hd ok.1.1, lowerCorner_sound hd ok.1.2, ?_⟩
  intro hl hr
  rcases ok.2 with (h | h) | h
  · have hc : (u : ℝ)*n < ((u : ℝ)+t0)*d := by exact_mod_cast h
    field_simp at hl
    linarith only [hl, hc]
  · have hc : ((u : ℝ)+t1)*d < (u : ℝ)*n := by exact_mod_cast h
    field_simp at hr
    linarith only [hr, hc]
  · have hc : ((u : ℝ)*n)^2 + ((b : ℝ)*d)^2 ≤ 2*((u : ℝ)*n)*((u : ℝ)*d) := by
      exact_mod_cast h
    field_simp
    linarith only [hc]

theorem cosOK_sound {j i k lo hi : ℕ} {a r b : ℝ} (ok : cosOK j i k lo hi = true)
    (ha : a ∈ Set.Icc (63+3*(j:ℝ)) (66+3*(j:ℝ)))
    (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (hb : b ∈ Set.Icc (63+3*(k:ℝ)) (66+3*(k:ℝ)))
    (hx : cosine a r b ∈ Set.Icc (-1:ℝ) 1) :
    -1 ≤ ((lo:ℝ)-10^15)/10^15 ∧ ((hi:ℝ)-10^15)/10^15 ≤ 1 ∧
      cosine a r b ∈ Set.Icc (((lo:ℝ)-10^15)/10^15) (((hi:ℝ)-10^15)/10^15) := by
  simp only [cosOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hhi, hlow⟩, hhigh⟩ := ok
  have hd : 0 < ((10^15 : ℕ) : ℝ) := by norm_num
  have ha0 : (0:ℝ) < 63+3*(j:ℝ) := by positivity
  have hb0 : (0:ℝ) ≤ 63+3*(k:ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [Nat.cast_nonneg (α := ℝ) lo]
  · have h : (hi : ℝ) ≤ 2*10^15 := by exact_mod_cast hhi
    linarith only [h]
  · rcases hlow with h | ⟨⟨hi0, e0⟩, e1⟩
    · subst lo
      norm_num
      exact hx.1
    · have he0 := lowerEdge_sound hd e0
      have he1 := lowerEdge_sound hd e1
      norm_num at he0 he1 ⊢
      exact le_cosine_of_edges ha0 ha.1 ha.2 (by exact_mod_cast hi0 : 0 < (i:ℝ))
        hr.1 hr.2 (hb0.trans hb.1) hb.2 he0 he1
  · rcases hhigh with h | ⟨⟨⟨⟨hi0, c00⟩, c01⟩, c10⟩, c11⟩
    · subst hi
      norm_num
      exact hx.2
    · have h00 := upperCorner_sound hd c00
      have h01 := upperCorner_sound hd c01
      have h10 := upperCorner_sound hd c10
      have h11 := upperCorner_sound hd c11
      norm_num at h00 h01 h10 h11 ⊢
      exact cosine_le_of_corners ha0 ha.1 ha.2 (by exact_mod_cast hi0 : 0 < (i:ℝ))
        hr.1 hr.2 hb0 hb.1 h00 h01 h10 h11

end Esgk.ShellBalance

namespace Esgk.ShellBalance

private theorem separation_same {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    separation x y true = Real.cos (Real.arccos x - Real.arccos y) := by
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [separation, if_true, Real.sqrt_mul h, Real.cos_sub,
    Real.cos_arccos hx.1 hx.2, Real.cos_arccos hy.1 hy.2, Real.sin_arccos]

private theorem separation_reflect (x y : ℝ) :
    separation x y false = -separation x (-y) true := by
  simp [separation, add_comm]

private theorem separation_swap (x y : ℝ) :
    separation x y true = separation y x true := by
  simp only [separation, mul_comm x y, mul_comm (1 - x ^ 2) (1 - y ^ 2)]

theorem separation_ge_neg_one {x y : ℝ} (same : Bool)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    -1 ≤ separation x y same := by
  cases same
  · have hny : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
    rw [separation_reflect, separation_same hx hny]
    exact neg_le_neg (Real.cos_le_one _)
  · rw [separation_same hx hy]
    exact Real.neg_one_le_cos _

private theorem separation_nested {a x y d : ℝ} (ha : -1 ≤ a) (hd : d ≤ 1)
    (hax : a ≤ x) (hxy : x ≤ y) (hyd : y ≤ d) :
    separation a d true ≤ separation x y true := by
  have had := hax.trans (hxy.trans hyd)
  rw [separation_same ⟨ha, had.trans hd⟩ ⟨ha.trans had, hd⟩,
    separation_same ⟨ha.trans hax, hxy.trans (hyd.trans hd)⟩
      ⟨ha.trans (hax.trans hxy), hyd.trans hd⟩]
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (Real.arccos_le_arccos hxy))
    ((sub_le_self _ (Real.arccos_nonneg d)).trans (Real.arccos_le_pi a))
    (sub_le_sub (Real.arccos_le_arccos hax) (Real.arccos_le_arccos hyd))

private theorem separation_of_corners {a b c d x y : ℝ} {same : Bool}
    {P : ℝ → Prop} (up : ∀ {u v : ℝ}, P u → u ≤ v → P v)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : P (separation a c same)) (had : P (separation a d same))
    (hbc : P (separation b c same)) (hbd : P (separation b d same))
    (hopp : same = false → a + c ≤ 0 → 0 ≤ b + d → P (-1)) :
    P (separation x y same) := by
  cases same
  · by_cases hl : a + c ≤ 0
    · by_cases hr : 0 ≤ b + d
      · exact up (hopp rfl hl hr) (separation_ge_neg_one false
          ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨hc.trans hy.1, hy.2.trans hd⟩)
      · rw [separation_reflect] at hbd ⊢
        exact up hbd (neg_le_neg (separation_nested (ha.trans hx.1)
          (neg_le.mp (hc.trans hy.1)) hx.2 (by linarith) (neg_le_neg hy.2)))
    · rw [separation_reflect, separation_swap] at hac ⊢
      exact up hac (neg_le_neg (separation_nested (neg_le_neg (hy.2.trans hd))
        (hx.2.trans hb) (neg_le_neg hy.1) (by linarith) hx.1))
  · rcases le_total x y with h | h
    · exact up had (separation_nested ha hd hx.1 h hy.2)
    · rw [separation_swap] at hbc ⊢
      exact up hbc (separation_nested hc hb hy.1 h hx.2)

theorem lt_separation {a b c d x y t : ℝ} {same : Bool}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : t < separation a c same) (had : t < separation a d same)
    (hbc : t < separation b c same) (hbd : t < separation b d same)
    (hopp : same = false → a + c ≤ 0 → 0 ≤ b + d → t < -1) :
    t < separation x y same :=
  separation_of_corners (P := (t < ·)) (fun h h' ↦ h.trans_le h')
    ha hb hc hd hx hy hac had hbc hbd hopp

end Esgk.ShellBalance

namespace Esgk.ShellBalance

private theorem chordCorner_real {q u w a b : ℝ} {same : Bool}
    (hq : 0 < q) (hu : 0 < u)
    (hx : (a-u)/u ∈ Set.Icc (-1 : ℝ) 1) (hy : (b-u)/u ∈ Set.Icc (-1 : ℝ) 1)
    (h : let pos := q*u*(a+b) < q*a*b + w*u^2
         let left := q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2
         let right := 2*q^2*a*b + 2*q*w*u*(a+b)
         if same then pos ∨ left < right else pos ∧ right < left) :
    (q-w)/q < separation ((a-u)/u) ((b-u)/u) same := by
  let x := (a-u)/u
  let y := (b-u)/u
  let z := q*a*b + w*u^2 - q*u*(a+b)
  let s := Real.sqrt ((1-x^2)*(1-y^2))
  let v := q*u^2*s
  have hs : s^2 = (1-x^2)*(1-y^2) := by
    apply Real.sq_sqrt
    change x ∈ Set.Icc (-1 : ℝ) 1 at hx
    change y ∈ Set.Icc (-1 : ℝ) 1 at hy
    exact mul_nonneg (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])
  have hv : 0 ≤ v := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hz : z = (q*(x*y) - (q-w))*u^2 := by
    unfold z x y
    field_simp
    ring
  have he : z^2 - v^2 =
      (q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2 -
      (2*q^2*a*b + 2*q*w*u*(a+b))) * u^2 := by
    unfold v z
    rw [mul_pow (q*u^2), hs]
    unfold x y
    field_simp
    ring
  have hsign : 0 < z + (if same then v else -v) := by
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · have hpos : 0 < z := sub_pos.mpr h.1
      have hsq : 0 < z^2 - v^2 := he ▸ by exact mul_pos (sub_pos.mpr h.2) (sq_pos_of_pos hu)
      nlinarith
    · rcases h with hpos | hneg
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hpos) hv
      · have hsq : z^2 - v^2 < 0 := by
          rw [he]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr hneg) (sq_pos_of_pos hu)
        nlinarith
  rw [div_lt_iff₀ hq]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg u)
  rw [hz] at hsign
  change (q-w)*u^2 < (x*y + (if same then s else -s))*q*u^2
  unfold v at hsign
  cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢ <;>
    linarith only [hsign]

private theorem chordCornerOK_sound {i idx a b : ℕ} {same : Bool}
    (ok : chordCornerOK i idx a b same = true)
    (hx : ((a:ℝ)-10^15)/10^15 ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ((b:ℝ)-10^15)/10^15 ∈ Set.Icc (-1 : ℝ) 1) :
    (2*((i:ℝ)+1)^2 - ((idx:ℝ)+1)^2)/(2*((i:ℝ)+1)^2) <
      separation (((a:ℝ)-10^15)/10^15) (((b:ℝ)-10^15)/10^15) same := by
  refine chordCorner_real (by positivity) (by positivity) hx hy ?_
  cases same <;> simp only [chordCornerOK, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok ⊢ <;> exact_mod_cast ok

private theorem chord_lt_cut {t r s R D : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hD : 0 < D) (he : t^2 = 2*r^2*(1-s)) (hs : (2*R^2-D^2)/(2*R^2) < s) :
    t < D := by
  have ht : t^2 < D^2 := by
    rw [he]
    by_cases h : 0 ≤ 1-s
    · have hsq : 2*r^2 ≤ 2*R^2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right hsq h).trans_lt ?_
      linarith only [(div_lt_iff₀ (by positivity : 0 < 2*R^2)).mp hs]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans_lt
        (sq_pos_of_pos hD)
  nlinarith

theorem chordOK_sound {i k l a b c d idx : ℕ} {same : Bool} {x y r t : ℝ}
    (ok : chordOK i k l a b c d idx same = true)
    (hx : -1 ≤ ((a:ℝ)-10^15)/10^15 ∧ ((b:ℝ)-10^15)/10^15 ≤ 1 ∧
      x ∈ Set.Icc (((a:ℝ)-10^15)/10^15) (((b:ℝ)-10^15)/10^15))
    (hy : -1 ≤ ((c:ℝ)-10^15)/10^15 ∧ ((d:ℝ)-10^15)/10^15 ≤ 1 ∧
      y ∈ Set.Icc (((c:ℝ)-10^15)/10^15) (((d:ℝ)-10^15)/10^15))
    (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (ht : t ≤ 132 + 3*((k:ℝ)+l))
    (he : t^2 = 2*r^2*(1 - separation x y same)) :
    idx ≤ 179 ∧ (idx = 179 ∨ t < (idx:ℝ)+1) := by
  simp only [chordOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with hend | ⟨hi, h⟩
  · exact ⟨hend.le, Or.inl hend⟩
  refine ⟨hi.le, Or.inr ?_⟩
  rcases h with (hlim | hdiam) | hcorners
  · exact ht.trans_lt (by exact_mod_cast hlim)
  all_goals
    refine chord_lt_cut ((Nat.cast_nonneg i).trans hr.1) hr.2 (by positivity)
      (by positivity) he ?_
  · have hdiam' : 2*((i:ℝ)+1) < (idx:ℝ)+1 := by exact_mod_cast hdiam
    refine lt_of_lt_of_le ?_ (separation_ge_neg_one same
      ⟨hx.1.trans hx.2.2.1, hx.2.2.2.trans hx.2.1⟩
      ⟨hy.1.trans hy.2.2.1, hy.2.2.2.trans hy.2.1⟩)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hdiam', (Nat.cast_nonneg (α := ℝ) i)]
  · rcases hcorners with ⟨⟨⟨⟨hopp, hac⟩, had⟩, hbc⟩, hbd⟩
    have hab := hx.2.2.1.trans hx.2.2.2
    have hcd := hy.2.2.1.trans hy.2.2.2
    have ha := And.intro hx.1 (hab.trans hx.2.1)
    have hb := And.intro (hx.1.trans hab) hx.2.1
    have hc := And.intro hy.1 (hcd.trans hy.2.1)
    have hd := And.intro (hy.1.trans hcd) hy.2.1
    refine lt_separation hx.1 hx.2.1 hy.1 hy.2.1 hx.2.2 hy.2.2
      (chordCornerOK_sound hac ha hc) (chordCornerOK_sound had ha hd)
      (chordCornerOK_sound hbc hb hc) (chordCornerOK_sound hbd hb hd) ?_
    intro hs hlo hhi
    rcases hopp with (heq | hl) | hh
    · simp [hs] at heq
    · have hl' : 2*(10:ℝ)^15 < (a:ℝ)+c := by exact_mod_cast hl
      linarith only [hlo, hl']
    · have hh' : (b:ℝ)+d < 2*(10:ℝ)^15 := by exact_mod_cast hh
      linarith only [hhi, hh']

end Esgk.ShellBalance

noncomputable section
namespace Esgk.ShellBalance

private theorem quadratic_nonneg {l t u c : ℝ} (f : ℝ → ℝ)
    (hf : ∀ x y, f x - f y = (x - y) * (c - x - y))
    (hlt : l ≤ t) (htu : t ≤ u) (hl : 0 ≤ f l) (hu : 0 ≤ f u) : 0 ≤ f t := by
  rcases le_total (2 * t) c with h | h
  · refine hl.trans (sub_nonneg.mp ?_)
    rw [hf]
    exact mul_nonneg (sub_nonneg.mpr hlt) (by linarith)
  · refine hu.trans (sub_nonneg.mp ?_)
    rw [hf]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htu) (by linarith)

private def score (x y z L : ℝ) : ℝ := 2*(x+y)*z - z^2 - (x-y)^2 - 4*z*L^2

theorem le_line_of_box {al a ah bl b bh rl r rh L : ℝ}
    (hal : 0 ≤ al) (ha₁ : al ≤ a) (ha₂ : a ≤ ah)
    (hbl : 0 ≤ bl) (hb₁ : bl ≤ b) (hb₂ : b ≤ bh)
    (hrl : 0 < rl) (hr₁ : rl ≤ r) (hr₂ : r ≤ rh)
    (hc : ∀ x, x = al ∨ x = ah → ∀ y, y = bl ∨ y = bh → ∀ z, z = rl ∨ z = rh →
      4*z^2*L^2 ≤ 2*(x^2+y^2)*z^2-z^4-(x^2-y^2)^2) :
    L ≤ line a b r := by
  have hr : 0 < r := hrl.trans_le hr₁
  have h : 0 ≤ score (a^2) (b^2) (r^2) L := by
    suffices hx : ∀ x, x = al ∨ x = ah → 0 ≤ score (x^2) (b^2) (r^2) L by
      exact quadratic_nonneg (c := 2 * (r^2 + b^2)) (fun x => score x (b^2) (r^2) L)
        (by intros; unfold score; ring)
        (pow_le_pow_left₀ hal ha₁ 2) (pow_le_pow_left₀ (hal.trans ha₁) ha₂ 2)
        (hx al (.inl rfl)) (hx ah (.inr rfl))
    intro x hx
    suffices hy : ∀ y, y = bl ∨ y = bh → 0 ≤ score (x^2) (y^2) (r^2) L by
      exact quadratic_nonneg (c := 2 * (r^2 + x^2)) (fun y => score (x^2) y (r^2) L)
        (by intros; unfold score; ring)
        (pow_le_pow_left₀ hbl hb₁ 2) (pow_le_pow_left₀ (hbl.trans hb₁) hb₂ 2)
        (hy bl (.inl rfl)) (hy bh (.inr rfl))
    intro y hy
    suffices hz : ∀ z, z = rl ∨ z = rh → 0 ≤ score (x^2) (y^2) (z^2) L by
      exact quadratic_nonneg (c := 2 * (x^2 + y^2) - 4 * L^2)
        (fun z => score (x^2) (y^2) z L) (by intros; unfold score; ring)
        (pow_le_pow_left₀ hrl.le hr₁ 2) (pow_le_pow_left₀ hr.le hr₂ 2)
        (hz rl (.inl rfl)) (hz rh (.inr rfl))
    intro z hz
    unfold score
    rw [← pow_mul, sub_nonneg]
    exact hc x hx y hy z hz
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 4 * r^2)]
  unfold score at h
  linarith only [h]

theorem bis_le_of_box {al a ah bl b bh rl r H : ℝ}
    (hal : 0 ≤ al) (ha₁ : al ≤ a) (ha₂ : a ≤ ah)
    (hbl : 0 ≤ bl) (hb₁ : bl ≤ b) (hb₂ : b ≤ bh)
    (hrl : 0 < rl) (hr₁ : rl ≤ r) (hH : 0 ≤ H)
    (h₁ : ah^2 - bl^2 ≤ 2 * rl * H) (h₂ : bh^2 - al^2 ≤ 2 * rl * H) :
    bis a b r ≤ H := by
  have hr : 0 < r := hrl.trans_le hr₁
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
  rw [mul_comm H]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr₁ (by norm_num : (0 : ℝ) ≤ 2)) hH)
  rw [abs_le]
  constructor
  · linarith only [h₂, pow_le_pow_left₀ hal ha₁ 2, pow_le_pow_left₀ (hbl.trans hb₁) hb₂ 2]
  · exact (sub_le_sub (pow_le_pow_left₀ (hal.trans ha₁) ha₂ 2)
      (pow_le_pow_left₀ hbl hb₁ 2)).trans h₁

theorem line_nonneg (a b r : ℝ) : 0 ≤ line a b r := Real.sqrt_nonneg _

theorem bis_le_ninety {a b r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 90)
    (hb : 0 ≤ b) (hb' : b ≤ 90) (hr : 0 < r) (hab : a ≤ b + r) (hba : b ≤ a + r) :
    bis a b r ≤ 90 := by
  unfold bis
  rw [div_le_iff₀ (by positivity : 0 < 2*r), sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  calc
    _ ≤ 180 * r := mul_le_mul (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by norm_num)
    _ = _ := by ring

end Esgk.ShellBalance
end

namespace Esgk.ShellBalance

private theorem bisCorner_sound {x y i hi : ℕ} (h : bisCorner x y i hi = true) :
    10*((x:ℝ)^2 - (y:ℝ)^2) < 18*i*((hi:ℝ)+1) := by
  simp only [bisCorner, Nat.ble_eq] at h
  have h' : 10*(x:ℝ)*x + 1 ≤ 10*(y:ℝ)*y + 18*i*((hi:ℝ)+1) := by exact_mod_cast h
  linarith only [h']

private theorem lineCorner_sound {x y z lo : ℕ} (h : lineCorner x y z lo = true) :
    4*(z:ℝ)^2*(9*(lo:ℝ)/10)^2 ≤
      2*((x:ℝ)^2+(y:ℝ)^2)*(z:ℝ)^2-(z:ℝ)^4-((x:ℝ)^2-(y:ℝ)^2)^2 := by
  simp only [lineCorner, Nat.ble_eq] at h
  have h' : 324*((z:ℝ)*z)*lo*lo +
      100*((z*z:ℝ)*(z*z) + (x*x:ℝ)*(x*x) + (y*y:ℝ)*(y*y)) ≤
      200*(((x*x:ℝ)+y*y)*(z*z) + (x*x:ℝ)*(y*y)) := by exact_mod_cast h
  linarith only [h']

private theorem lineCorners_sound {al ah bl bh i lo : ℕ} (h : lineCorners al ah bl bh i lo = true) :
    ∀ x : ℝ, x = al ∨ x = ah → ∀ y : ℝ, y = bl ∨ y = bh →
    ∀ z : ℝ, z = i ∨ z = ((i+1 : ℕ) : ℝ) →
      4*z^2*(9*(lo:ℝ)/10)^2 ≤ 2*(x^2+y^2)*z^2-z^4-(x^2-y^2)^2 := by
  simp only [lineCorners, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩
  rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) <;> apply lineCorner_sound <;> assumption

private theorem bisCorners_sound {al ah bl bh i hi : ℕ} {a r b : ℝ}
    (ha : a ∈ Set.Icc (al:ℝ) ah) (hb : b ∈ Set.Icc (bl:ℝ) bh)
    (hi₀ : 1 ≤ i) (hr : (i:ℝ) ≤ r)
    (h₁ : bisCorner ah bl i hi = true) (h₂ : bisCorner bh al i hi = true) :
    10 * bis a b r < 9 * ((hi:ℝ)+1) := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from hi₀)
  let m := max 0 (max ((ah:ℝ)^2 - (bl:ℝ)^2) ((bh:ℝ)^2 - (al:ℝ)^2))
  have hm : 10*m < 18*i*((hi:ℝ)+1) := by
    unfold m
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact max_lt (by rw [mul_zero]; positivity) (max_lt (bisCorner_sound h₁) (bisCorner_sound h₂))
  have hd : 0 < 2*(i:ℝ) := by positivity
  have hbis : bis a b r ≤ m / (2*i) := by
    refine bis_le_of_box (by positivity) ha.1 ha.2 (by positivity) hb.1 hb.2 hi' hr
      (div_nonneg (le_max_left _ _) hd.le) ?_ ?_
    · rw [mul_div_cancel₀ _ hd.ne']
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [mul_div_cancel₀ _ hd.ne']
      exact (le_max_right _ _).trans (le_max_right _ _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbis (by norm_num : (0:ℝ) ≤ 10)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hd]
  linarith only [hm]

theorem offsetOK_sound {j i k hi lo : ℕ} {a r b : ℝ} (ok : offsetOK j i k hi lo = true)
    (ha : a ∈ Set.Icc (63+3*(j:ℝ)) (66+3*(j:ℝ))) (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (hb : b ∈ Set.Icc (63+3*(k:ℝ)) (66+3*(k:ℝ))) (hr0 : 0 < r)
    (ha90 : a ≤ 90) (hb90 : b ≤ 90) (hab : a ≤ b+r) (hba : b ≤ a+r) :
    hi ≤ 100 ∧ lo ≤ 100 ∧ 10 * bis a b r < 9 * ((hi:ℝ)+1) ∧ 9 * lo ≤ 10 * line a b r := by
  simp only [offsetOK, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at ok
  rcases ok with ⟨⟨⟨hhi, hlo⟩, hu⟩, hl⟩
  have ha' : a ∈ Set.Icc ((63+3*j : ℕ):ℝ) ((66+3*j : ℕ):ℝ) := by push_cast; exact ha
  have hb' : b ∈ Set.Icc ((63+3*k : ℕ):ℝ) ((66+3*k : ℕ):ℝ) := by push_cast; exact hb
  refine ⟨hhi, hlo, ?_, ?_⟩
  · rcases hu with hu | ⟨⟨hi₀, h₁⟩, h₂⟩
    · have hub := bis_le_ninety (le_trans (by positivity) ha.1) ha90
        (le_trans (by positivity) hb.1) hb90 hr0 hab hba
      have : (100:ℝ) ≤ hi := by exact_mod_cast hu
      linarith only [this, hub]
    · exact bisCorners_sound ha' hb' hi₀ hr.1 h₁ h₂
  · rcases hl with hl | ⟨hi₀, hc⟩
    · rw [Nat.eq_zero_of_le_zero hl, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by norm_num) (line_nonneg _ _ _)
    · have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from hi₀)
      have hr' : r ≤ ((i+1 : ℕ):ℝ) := by push_cast; exact hr.2
      have hlb := le_line_of_box (by positivity) ha'.1 ha'.2 (by positivity) hb'.1 hb'.2
        hi' hr.1 hr' (lineCorners_sound hc)
      linarith only [hlb]

end Esgk.ShellBalance

namespace Esgk.ShellBalance

private theorem rowH_int (j : Fin 9) : rowH j = (intH j : ℝ) / 100000000 := by
  fin_cases j <;> norm_num [rowH, intH]

private theorem rowV_int (j : Fin 9) : rowV j = (intV j : ℝ) / 100000000 := by
  fin_cases j <;> norm_num [rowV, intV]

private lemma coeff_sq_le_max {l t u : ℝ} (c : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Set.Icc l u) : c * t ^ 2 ≤ max (c * l ^ 2) (c * u ^ 2) := by
  rcases le_total c 0 with h | h
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hl ht.1 2) h)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.trans ht.1) ht.2 2) h)

theorem momentOK_sound {j : Fin 9} {i d y budget : ℕ} {a r : ℝ}
    (ok : momentOK j.val i d y budget = true)
    (ha : a ∈ Set.Icc (63 + 3 * (j.val : ℝ)) (66 + 3 * (j.val : ℝ)))
    (hr : r ∈ Set.Icc (i : ℝ) (i + 1)) :
    moment j (a / 90) (r / 90) d + (y : ℝ) / 100000000 * d * (3 - (d : ℝ)) +
      (budget : ℝ) / 100000000 ≤ 1 + d := by
  unfold momentOK at ok
  dsimp only at ok
  have hok := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true ok)
  push_cast at hok
  have har := coeff_sq_le_max ((d : ℝ) * (intH j : ℝ)) (by positivity) ha
  have hrr := coeff_sq_le_max (((d : ℝ) - 6) * (-6187828) + (3 - d) * (intH j : ℝ))
    (by positivity) hr
  rw [moment, rowH_int, rowV_int]
  linarith only [hok, har, hrr]

end Esgk.ShellBalance

namespace Esgk.ShellBalance

private theorem side_eq (p q r : Bool) :
    ((p == q) == (p == r)) = (q == r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem costOK_sound {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) (C : ℝ → ℝ)
    (hW : ∀ a b, W a b = W b a) (hs : s.card ≤ 3)
    (j i : Nat) (u : Row) (k : Fin n → Nat) (b : Fin n → Bool)
    (ok : costOK j i u = true)
    (hp : ∀ a ∈ s, k a < 9 ∧ possible j i (k a) = true)
    (hc : ∀ d : Nat, d < 4 →
      C d + Y * d * (3 - (d : ℝ)) + (u.budget d : ℝ) / 100000000 ≤ 1 + d)
    (ha : ∀ a ∈ s, W z a + F z a + H z a - L z a + 1 ≤ (u.arm (k a) : ℝ) / 100000000)
    (hb : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' →
      (u.base (k a) (k a') (b a == b a') : ℝ) / 100000000 ≤ W a a') :
    C s.card + charge W F H L Y z s ≤ 1 := by
  unfold costOK at ok
  have checkOne (a : Fin n) (hma : a ∈ s) :=
    Bool.and_eq_true_iff.mp (of_perLeaf ok (hp a hma).1 (hp a hma).2)
  have checkTwo (a a' : Fin n) (hma : a ∈ s) (hma' : a' ∈ s) :=
    Bool.and_eq_true_iff.mp (of_perLeaf (checkOne a hma).2 (hp a' hma').1 (hp a' hma').2)
  apply small_charge_le W F H L Y z s C hW hs
  · have hbudget := hc 0 (by decide)
    have hnonneg : (0 : ℝ) ≤ (u.budget 0 : ℝ) / 100000000 := by positivity
    norm_num at hbudget
    linarith only [hbudget, hnonneg]
  · intro a hma
    have hbudget := hc 1 (by decide)
    norm_num at hbudget
    have hcost : (u.arm (k a) : ℝ) ≤ u.budget 1 := by
      exact_mod_cast Nat.le_of_ble_eq_true (checkOne a hma).1
    linarith only [hbudget, ha a hma, hcost]
  · intro a hma a' hma' hne
    have hbudget := hc 2 (by decide)
    norm_num at hbudget
    have checks := Bool.and_eq_true_iff.mp (checkTwo a a' hma hma').1
    have hcostNat : u.arm (k a) + u.arm (k a') ≤
        u.budget 2 + u.base (k a) (k a') (b a == b a') := by
      cases b a == b a'
      · exact Nat.le_of_ble_eq_true checks.1
      · exact Nat.le_of_ble_eq_true checks.2
    have hcost := Nat.cast_le (α := ℝ).mpr hcostNat
    push_cast at hcost
    linarith only [hbudget, ha a hma, ha a' hma', hb a hma a' hma' hne, hcost]
  · intro a hma a' hma' a'' hma'' haa' haa'' ha'a''
    have hbudget := hc 3 (by decide)
    norm_num at hbudget
    have checks := of_perLeaf (checkTwo a a' hma hma').2
      (hp a'' hma'').1 (hp a'' hma'').2
    simp only [Bool.and_eq_true] at checks
    have hcostNat : u.arm (k a) + u.arm (k a') + u.arm (k a'') ≤ u.budget 3 +
        u.base (k a) (k a') (b a == b a') + u.base (k a) (k a'') (b a == b a'') +
        u.base (k a') (k a'') (b a' == b a'') := by
      rw [← side_eq (b a) (b a') (b a'')]
      cases b a == b a' <;> cases b a == b a''
      · exact Nat.le_of_ble_eq_true checks.1.1.1
      · exact Nat.le_of_ble_eq_true checks.1.1.2
      · exact Nat.le_of_ble_eq_true checks.1.2
      · exact Nat.le_of_ble_eq_true checks.2
    have hcost := Nat.cast_le (α := ℝ).mpr hcostNat
    push_cast at hcost
    linarith only [hbudget, ha a hma, ha a' hma', ha a'' hma'',
      hb a hma a' hma' haa', hb a hma a'' hma'' haa'', hb a' hma' a'' hma'' ha'a'', hcost]

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open EuclideanGeometry

private theorem arm_bound {W F H L U D A : ℕ} (hu : H ≤ U) (hd : D ≤ L)
    (h : W + F + U ≤ A + D) :
    (W : ℝ) / 100000000 + ((F : ℝ) / 100000000 - 1) + (H : ℝ) / 100000000 -
      (L : ℝ) / 100000000 + 1 ≤ (A : ℝ) / 100000000 := by
  have h' : (W : ℝ) + F + H ≤ A + L := by
    exact_mod_cast (show W + F + H ≤ A + L by omega)
  linarith only [h']

theorem local_price {n : ℕ} {p : Config n} {w : Weights} (hw : Valid w)
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (o : Point) (s : ℝ) (hs : 0 < s)
    (ann : ∀ z, dist (p z) o * s ∈ Set.Icc (63 : ℝ) 90)
    (sym : ∀ a b, priceW w p o s a b = priceW w p o s b a)
    (z : Fin n) (r : ℝ) (hr : r ∈ OrderedDistanceValues p) :
    moment (cellOf (rad p o s z)) (rad p o s z / 90) (r*s/90)
      ((DistanceOutNeighborsAtValue p z r).card : ℝ) + price w p o s z r ≤ 1 := by
  obtain ⟨hr0, hr180, hcard, heq⟩ := shell_facts hp hgp o s hs ann z r hr
  let k := binOf p o s
  let i := lb (r*s)
  let S := DistanceOutNeighborsAtValue p z r
  let b := fun a => side o (p z) (p a)
  have hk (a) : k a < 9 := (cellOf (rad p o s a)).isLt
  have hrad (a) : rad p o s a ∈ Set.Icc (63 + 3 * (k a : ℝ)) (66 + 3 * (k a : ℝ)) :=
    cellOf_mem (ann a)
  have hpos (a) : 0 < rad p o s a := lt_of_lt_of_le (by norm_num) (ann a).1
  have hlen : r*s ∈ Set.Icc (i : ℝ) (i + 1) := lb_mem ⟨hr0.le, hr180⟩
  obtain ⟨u, hu⟩ := hw.2 (k z) (hk z) i (lb_lt _)
  simp only [rowOK, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨hm, hl⟩, hb⟩, hc⟩ := hu
  have tri (a) (ha : a ∈ S) :
      rad p o s z ≤ rad p o s a + r*s ∧ rad p o s a ≤ rad p o s z + r*s ∧
      r*s ≤ rad p o s z + rad p o s a := by
    have ht := scaled_triangle o (p z) (p a) hs
    rw [heq a ha] at ht
    exact ht
  have hpossible (a) (ha : a ∈ S) : k a < 9 ∧ possible (k z) i (k a) = true := by
    obtain ⟨h1, h2, h3⟩ := tri a ha
    obtain ⟨ht, ht', ht''⟩ := dist_triangle_mem (hrad z) (hrad a) hlen h1 h2 h3
    simp only [possible, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hk a, ⟨ht, ht'⟩, ht''⟩
  have leaf (a) (ha : a ∈ S) := Bool.and_eq_true_iff.mp
    (of_perLeaf hl (hk a) (hpossible a ha).2)
  have hcos (a) (ha : a ∈ S) := cosOK_sound
    (Bool.and_eq_true_iff.mp (leaf a ha).1).1 (hrad z) hlen (hrad a)
    (cosine_mem (hpos z) hr0 (hpos a).le (by rw [add_comm]; exact (tri a ha).1)
      (tri a ha).2.2 (tri a ha).2.1)
  refine costOK_sound (priceW w p o s) (priceF w p o s) (priceH w p o s) (priceL w p o s)
    (priceY w) z S (moment (cellOf (rad p o s z)) (rad p o s z / 90) (r*s/90))
    sym hcard (k z) i u k b hc hpossible ?_ ?_ ?_
  · intro d hd
    exact momentOK_sound (j := cellOf (rad p o s z)) (of_every hm hd) (hrad z) hlen
  · intro a ha
    obtain ⟨hup, hdn, hbis, hline⟩ := offsetOK_sound
      (Bool.and_eq_true_iff.mp (leaf a ha).1).2 (hrad z) hlen (hrad a) hr0
      (ann z).2 (ann a).2 (tri a ha).1 (tri a ha).2.1
    have hza : len p s z a = r*s := heq a ha
    unfold priceW priceF priceH priceL
    rw [hza]
    exact arm_bound (y_upper hw.1 hup hbis) (y_lower hw.1 hdn hline)
      (Nat.ble_eq.mp (leaf a ha).2)
  · intro a ha a' ha' _
    have hboth := Bool.and_eq_true_iff.mp
      (of_perLeaf (of_perLeaf hb (hk a) (hpossible a ha).2) (hk a') (hpossible a' ha').2)
    have hbase : baseOK w i u (k a) (k a') (b a == b a') = true := by
      cases (b a == b a')
      · exact hboth.1
      · exact hboth.2
    simp only [baseOK, Bool.and_eq_true, Nat.ble_eq] at hbase
    have ht : len p s a a' ≤ 132 + 3 * ((k a : ℝ) + k a') := by
      have htriangle : len p s a a' ≤ rad p o s a + rad p o s a' :=
        (scaled_triangle o (p a) (p a') hs).2.2
      linarith only [htriangle, (hrad a).2, (hrad a').2]
    have hidx := chordOK_sound hbase.1 (hcos a ha) (hcos a' ha') hlen ht
      (arm_chord o (p z) (p a) (p a') s (r*s) hs (hpos z) hr0 (heq a ha) (heq a' ha'))
    have hweight := hbase.2.trans (weight_lower hw.1 (hk a) (hk a') hidx)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hweight) (by norm_num)

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open scoped BigOperators

variable {n : ℕ} {p : Config n}

private lemma palette_identity (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p) :
    3 * (∑ r ∈ OrderedDistanceValues p, r ^ 2) - centroidSquaredMass p =
      (n : ℝ) * distanceAnnulusRadius p ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpos : 0 < distanceAnnulusRadiusSq p := Real.sqrt_pos.mp hs
  rw [distanceAnnulusRadius, Real.sq_sqrt hpos.le, distanceAnnulusRadiusSq,
    mul_div_cancel₀ _ hn']

private lemma normalized_deficit (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p)
    (z : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
        (3 - ((DistanceOutNeighborsAtValue p z r).card : ℝ)) *
          (r / distanceAnnulusRadius p) ^ 2 =
      (n : ℝ) * (1 - (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2) := by
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn]
  field_simp
  linarith only [palette_identity hn hs]

private lemma normalized_six_sub_degree (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p)
    (z : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
        (6 - ((DistanceOutNeighborsAtValue p z r).card : ℝ)) *
          (r / distanceAnnulusRadius p) ^ 2 =
      (n : ℝ) + centroidSquaredMass p / distanceAnnulusRadius p ^ 2 +
        n * (1 - (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2) := by
  have hpal : 3 * (∑ r ∈ OrderedDistanceValues p, (r / distanceAnnulusRadius p) ^ 2) =
      (n : ℝ) + centroidSquaredMass p / distanceAnnulusRadius p ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
    field_simp
    linarith only [palette_identity hn hs]
  rw [← hpal, ← normalized_deficit hn hs z, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private noncomputable def correction (p : Config n) (z : Fin n) : ℝ :=
  (-6187828 / 100000000) *
    (n * (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2 -
      centroidSquaredMass p / distanceAnnulusRadius p ^ 2)

private lemma sum_correction (p : Config n) : ∑ z, correction p z = 0 := by
  simp only [correction, div_pow, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, centroidSquaredMass]
  ring

private lemma cellCost_add_correction_le (hp : Function.Injective p) (hn : 0 < n)
    (hs : 0 < distanceAnnulusRadius p) (z : Fin n) (j : Fin 9)
    (hlower : (21 + (j.val : ℝ)) / 30 ≤ dist (p z) (configCentroid p) / distanceAnnulusRadius p) :
    cellCost j n (NumDistances p) + correction p z ≤
      ∑ r ∈ OrderedDistanceValues p,
        moment j (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
          (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) := by
  have hH : rowH j ≤ 0 := by fin_cases j <;> norm_num [rowH]
  have hsq := pow_le_pow_left₀ (by positivity) hlower 2
  have hedge := mul_le_mul_of_nonpos_left (sub_le_sub_left hsq 1) hH
  have hdeg : (∑ r ∈ OrderedDistanceValues p,
      ((DistanceOutNeighborsAtValue p z r).card : ℝ)) = (n : ℝ) - 1 := by
    rw [← Nat.cast_sum, distanceDegreeProfile_sum_eq_pred p z, Nat.cast_sub (by omega)]
    norm_num
  rw [numDistances_eq_numDistancesOrdered_of_injective hp]
  simp only [moment, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hdeg, normalized_six_sub_degree hn hs z,
    normalized_deficit hn hs z, Finset.sum_const, nsmul_eq_mul]
  unfold cellCost correction NumDistancesOrdered
  linarith only [hedge]

theorem from_shells (hp : Function.Injective p) (hn : 2 ≤ n)
    (cell : Fin n → Fin 9) (P : Fin n → ℝ → ℝ)
    (hs : 0 < distanceAnnulusRadius p)
    (hlower : ∀ z, (21 + ((cell z).val : ℝ)) / 30 ≤
      dist (p z) (configCentroid p) / distanceAnnulusRadius p)
    (hsum : 0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, P z r)
    (hloc : ∀ z, ∀ r ∈ OrderedDistanceValues p,
      moment (cell z) (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
        (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) +
          P z r ≤ 1) :
    (∑ z, cellCost (cell z) (n : ℝ) (NumDistances p : ℝ)) ≤
      (n : ℝ) * (NumDistances p : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
    Finset.sum_le_sum (s := OrderedDistanceValues p) (hloc z)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hrows := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
    cellCost_add_correction_le hp (by omega) hs z (cell z) (hlower z)
  rw [Finset.sum_add_distrib, sum_correction, add_zero] at hrows
  apply hrows.trans
  rw [numDistances_eq_numDistancesOrdered_of_injective hp]
  exact (le_add_of_nonneg_right hsum).trans h

end Esgk.ShellBalance

namespace Esgk.ShellBalance
open EuclideanGeometry

private lemma scaled_annulus {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n)
    (hD : (NumDistances p : ℝ) ≤ 451 / 1200 * (n : ℝ) - 1 / 3) :
    ∀ z, dist (p z) (configCentroid p) * (90 / distanceAnnulusRadius p) ∈
      Set.Icc (63 : ℝ) 90 := by
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hcap := distanceOutNeighborsAtValue_card_le_three_of_noFourCocircular hp hgp.2
  have hρ := distanceAnnulusRadius_pos hp hn hcap
  obtain ⟨_, hsq, hu⟩ := distanceAnnulusRadius_bounds hn' hcap
  rw [numDistances_eq_numDistancesOrdered_of_injective hp] at hD
  have hf : (49 : ℝ) / 100 ≤ 1 - 4 * (3 * (NumDistancesOrdered p : ℝ) - n + 1) / n := by
    rw [le_sub_comm, div_le_iff₀ hnR]
    linarith
  intro z
  have hl : 7 / 10 * distanceAnnulusRadius p ≤ dist (p z) (configCentroid p) := by
    refine (abs_le_of_sq_le_sq' ?_ dist_nonneg).2
    rw [mul_pow, hsq]
    have hR := (distanceAnnulusRadiusSq_bounds hn' hcap).1
    linarith only [mul_le_mul_of_nonneg_left hf hR,
      centroid_sq_ge_distanceAnnulusRadiusSq_mul_deficit hn' hcap z]
  rw [Set.mem_Icc, ← mul_div_assoc, le_div_iff₀ hρ, div_le_iff₀ hρ]
  constructor <;> linarith only [hl, hu z]

theorem finish {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n)
    (inner : ∀ (s : ℝ), 0 < s → s = 90 / distanceAnnulusRadius p →
      (∀ z, dist (p z) (configCentroid p) * s ∈ Set.Icc (63 : ℝ) 90) →
      ∃ (cell : Fin n → Fin 9) (P : Fin n → ℝ → ℝ),
        (∀ z, (21 + ((cell z).val : ℝ)) / 30 ≤
          dist (p z) (configCentroid p) / distanceAnnulusRadius p) ∧
        (0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, P z r) ∧
        (∀ z, ∀ r ∈ OrderedDistanceValues p,
          moment (cell z) (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
            (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) +
              P z r ≤ 1)) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (NumDistances p : ℝ)) := by
  by_cases hD : (NumDistances p : ℝ) ≤ 451 / 1200 * (n : ℝ) - 1 / 3
  · have hρ := distanceAnnulusRadius_pos hp hn
      (distanceOutNeighborsAtValue_card_le_three_of_noFourCocircular hp hgp.2)
    obtain ⟨cell, P, hl, hsum, hloc⟩ := inner _ (div_pos (by norm_num) hρ) rfl
      (scaled_annulus hp hgp hn hD)
    exact finite_bound hn cell fun _ ↦ from_shells hp hn cell P hρ hl hsum hloc
  · exact finite_bound hn (fun _ ↦ 0) fun h ↦ (hD h).elim

end Esgk.ShellBalance

open Esgk Esgk.ShellBalance EuclideanGeometry

theorem solution {w : Esgk.ShellBalance.Weights} (hw : Esgk.ShellBalance.Valid w)
    {n : ℕ} {p : Esgk.Config n} (hp : Function.Injective p)
    (hgp : EuclideanGeometry.InGeneralPosition (Esgk.Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (Esgk.NumDistances p : ℝ) ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (Esgk.NumDistances p : ℝ)) := by
  apply finish hp hgp hn
  intro s hs he ann
  let o := configCentroid p
  have scale (x : ℝ) : x * s / 90 = x / distanceAnnulusRadius p := by
    rw [he]
    ring
  have radius (z : Fin n) :
      rad p o s z / 90 = dist (p z) (configCentroid p) / distanceAnnulusRadius p :=
    scale _
  refine ⟨fun z => cellOf (rad p o s z), price w p o s, ?_,
    price_sum hw.1 hp hgp o s hs, ?_⟩
  · intro z
    rw [← radius z]
    have h := (cellOf_mem (a := rad p o s z) (ann z)).1
    linarith
  · intro z r hr
    rw [← radius z, ← scale r]
    exact local_price hw hp hgp o s hs ann (priceW_symm hw.1 p o s) z r hr
