-- Prove2me | solution 1 for HirschDim4.cube_dim4_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:52:52.3539+00:00
-- url     : https://prove2.me/submissions/9464cff4-1b5b-44b7-a44a-f205e8793cfb

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_0e.hex_bb.Def_SantosHirsch_Counter_Setting

open scoped RealInnerProductSpace
open Set

namespace HirschDim4

noncomputable section

/-! # The 4-cube is Hirsch-sharp

`[0,1]⁴` has 8 facets and diameter exactly `4 = n - d`.  This file provides the
lower-bound half of `H_b(8,4) = 4`: the cube is a bounded facet presentation
whose vertices `0` and `1⁴` are at graph distance `4`. -/

/-- Row `i` of the cube: for `i < 4` the normal `e_i`, else `-e_{i-4}`. -/
def cubeRow (i : Fin 8) : EuclideanSpace ℝ (Fin 4) :=
  if h : (i : ℕ) < 4 then EuclideanSpace.single ⟨(i : ℕ), h⟩ 1
  else EuclideanSpace.single ⟨(i : ℕ) - 4, by omega⟩ (-1)

/-- Right-hand side of row `i`: `1` for the upper rows, `0` for the lower rows. -/
def cubeRhs (i : Fin 8) : ℝ := if (i : ℕ) < 4 then 1 else 0

/-- The 4-cube `[0,1]⁴` as an H-polyhedron with 8 facets. -/
def cube : Set (EuclideanSpace ℝ (Fin 4)) := Hirsch.Hpoly cubeRow cubeRhs

/-- The row `x_j ≤ 1`. -/
def upIdx (j : Fin 4) : Fin 8 := ⟨(j : ℕ), by omega⟩

/-- The row `0 ≤ x_j` (i.e. `-x_j ≤ 0`). -/
def lowIdx (j : Fin 4) : Fin 8 := ⟨(j : ℕ) + 4, by omega⟩

lemma cubeRow_upper (j : Fin 4) : cubeRow (upIdx j) = EuclideanSpace.single j 1 := by
  have h : ((upIdx j : Fin 8) : ℕ) < 4 := by simp [upIdx]
  simp [cubeRow, upIdx, h]

lemma cubeRow_lower (j : Fin 4) : cubeRow (lowIdx j) = EuclideanSpace.single j (-1) := by
  have h : ¬ ((lowIdx j : Fin 8) : ℕ) < 4 := by simp [lowIdx]
  have hval : ((lowIdx j : Fin 8) : ℕ) - 4 = (j : ℕ) := by simp [lowIdx]
  simp [cubeRow, lowIdx, h, hval]

lemma cubeRhs_upper (j : Fin 4) : cubeRhs (upIdx j) = 1 := by
  have h : ((upIdx j : Fin 8) : ℕ) < 4 := by simp [upIdx]
  simp [cubeRhs, upIdx, h]

lemma cubeRhs_lower (j : Fin 4) : cubeRhs (lowIdx j) = 0 := by
  have h : ¬ ((lowIdx j : Fin 8) : ℕ) < 4 := by simp [lowIdx]
  simp [cubeRhs, lowIdx, h]

/-- Every index is an upper or a lower row. -/
lemma eq_upIdx_or_lowIdx (i : Fin 8) :
    (∃ j : Fin 4, i = upIdx j) ∨ (∃ j : Fin 4, i = lowIdx j) := by
  by_cases h : (i : ℕ) < 4
  · left; exact ⟨⟨(i : ℕ), h⟩, by ext; simp [upIdx]⟩
  · right; exact ⟨⟨(i : ℕ) - 4, by omega⟩, by ext; simp [lowIdx]; omega⟩

lemma inner_upper (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪cubeRow (upIdx j), x⟫ = x j := by
  rw [cubeRow_upper]
  simp [EuclideanSpace.inner_single_left]

lemma inner_lower (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪cubeRow (lowIdx j), x⟫ = -x j := by
  rw [cubeRow_lower]
  simp [EuclideanSpace.inner_single_left]

/-- Membership in the cube is coordinatewise membership in `[0,1]`. -/
lemma mem_cube {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ cube ↔ ∀ j : Fin 4, 0 ≤ x j ∧ x j ≤ 1 := by
  constructor
  · intro hx j
    have hup := hx (upIdx j)
    have hlow := hx (lowIdx j)
    rw [inner_upper, cubeRhs_upper] at hup
    rw [inner_lower, cubeRhs_lower] at hlow
    constructor <;> linarith
  · intro hx i
    obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := eq_upIdx_or_lowIdx i
    · rw [inner_upper, cubeRhs_upper]; exact (hx j).2
    · rw [inner_lower, cubeRhs_lower]; linarith [(hx j).1]

/-- The point with coordinate `v` at `j` and `1/2` elsewhere. -/
def boxPoint (v : ℝ) (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k => if k = j then v else 1/2)

lemma boxPoint_self (v : ℝ) (j : Fin 4) : boxPoint v j j = v := by
  simp [boxPoint]

lemma boxPoint_other (v : ℝ) (j k : Fin 4) (hk : k ≠ j) : boxPoint v j k = 1/2 := by
  simp [boxPoint, hk]

lemma onePoint_apply (j : Fin 4) : (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))) j = 1 := by
  simp

/-- The cube is bounded. -/
lemma cube_bounded : Bornology.IsBounded cube := by
  refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := 0) (r := 2)) ?_
  intro x hx
  rw [mem_cube] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = ∑ j : Fin 4, (x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x]
    simp [Real.norm_eq_abs, sq_abs]
  have hle : ∑ j : Fin 4, (x j) ^ 2 ≤ 4 := by
    calc ∑ j : Fin 4, (x j) ^ 2 ≤ ∑ _j : Fin 4, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [(hx j).1, (hx j).2]
      _ = 4 := by simp
  have h2 : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
  simpa using h2

/-- Extreme points of the cube are exactly the `0/1` points. -/
lemma extreme_cube {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ Set.extremePoints ℝ cube ↔ x ∈ cube ∧ ∀ j : Fin 4, x j = 0 ∨ x j = 1 := by
  constructor
  · intro hx
    rw [mem_extremePoints_iff_left] at hx
    refine ⟨hx.1, fun j => ?_⟩
    by_contra h
    push_neg at h
    obtain ⟨h0, h1⟩ := h
    have hb := (mem_cube.mp hx.1) j
    have hlt : 0 < x j := lt_of_le_of_ne hb.1 (Ne.symm h0)
    have hgt : x j < 1 := lt_of_le_of_ne hb.2 h1
    set eps : ℝ := min (x j) (1 - x j) / 2 with heps
    have heps_pos : 0 < eps := by
      have hmin : 0 < min (x j) (1 - x j) := lt_min hlt (by linarith)
      rw [heps]; linarith
    have heps_le : eps ≤ x j := by
      have hmin : min (x j) (1 - x j) ≤ x j := min_le_left _ _
      rw [heps]; linarith
    have heps_le' : eps ≤ 1 - x j := by
      have hmin : min (x j) (1 - x j) ≤ 1 - x j := min_le_right _ _
      rw [heps]; linarith
    set p : EuclideanSpace ℝ (Fin 4) := x + eps • EuclideanSpace.single j 1 with hp
    set q : EuclideanSpace ℝ (Fin 4) := x - eps • EuclideanSpace.single j 1 with hq
    have hpj : p j = x j + eps := by simp [hp]
    have hqj : q j = x j - eps := by simp [hq]
    have hp_cube : p ∈ cube := by
      rw [mem_cube]
      intro k
      by_cases hk : k = j
      · subst hk
        constructor
        · rw [hpj]; linarith [hb.1]
        · rw [hpj]; linarith [heps_le']
      · have hpk : p k = x k := by simp [hp, hk]
        rw [hpk]
        exact (mem_cube.mp hx.1) k
    have hq_cube : q ∈ cube := by
      rw [mem_cube]
      intro k
      by_cases hk : k = j
      · subst hk
        constructor
        · rw [hqj]; linarith [heps_le]
        · rw [hqj]; linarith [hb.2]
      · have hqk : q k = x k := by simp [hq, hk]
        rw [hqk]
        exact (mem_cube.mp hx.1) k
    have hmem : x ∈ openSegment ℝ p q := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hp, hq]
      module
    have hp_eq : p = x := hx.2 p hp_cube q hq_cube hmem
    have hne : p j ≠ x j := by rw [hpj]; linarith [heps_pos]
    exact hne (congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z j) hp_eq)
  · intro ⟨hx_cube, hx01⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨hx_cube, ?_⟩
    intro p hp q hq hmem
    obtain ⟨a, b, ha, hb, hab, hsum⟩ := hmem
    have hcoord : ∀ j : Fin 4, x j = a * p j + b * q j := by
      intro j
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z j) hsum.symm
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have hcoord_eq : ∀ j : Fin 4, p j = x j := by
      intro j
      rcases hx01 j with h0 | h1
      · have hpn : 0 ≤ p j := (mem_cube.mp hp j).1
        have hqn : 0 ≤ q j := (mem_cube.mp hq j).1
        have := hcoord j
        nlinarith
      · have hpn : p j ≤ 1 := (mem_cube.mp hp j).2
        have hqn : q j ≤ 1 := (mem_cube.mp hq j).2
        have := hcoord j
        nlinarith
    have hp_eq : p = x := by
      rw [WithLp.ext_iff]
      funext j
      exact hcoord_eq j
    exact hp_eq

/-- Coordinate bound: `|v k| ≤ ‖v‖`. -/
lemma abs_apply_le_norm (v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) : |v k| ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ∑ j : Fin 4, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq v]
    simp [Real.norm_eq_abs, sq_abs]
  have hsingle : (v k) ^ 2 ≤ ∑ j : Fin 4, (v j) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 4 => (v j) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
  nlinarith [norm_nonneg v, abs_nonneg (v k), sq_abs (v k)]

/-- The cube has nonempty interior. -/
lemma cube_interior_nonempty : (interior cube).Nonempty := by
  refine ⟨boxPoint (1/2) 0, ?_⟩
  have hsub : Metric.ball (boxPoint (1/2) 0) (1/4) ⊆ cube := by
    intro y hy
    rw [mem_cube]
    intro j
    have hdist : ‖y - boxPoint (1/2) 0‖ < 1/4 := by
      have := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using this
    have hcoord : |(y - boxPoint (1/2) 0) j| ≤ ‖y - boxPoint (1/2) 0‖ :=
      abs_apply_le_norm _ j
    have hsplit : y j = (boxPoint (1/2) 0) j + (y - boxPoint (1/2) 0) j := by
      simp
    have hc : (boxPoint (1/2) 0) j = 1/2 := by
      by_cases hj : j = 0
      · subst hj; exact boxPoint_self _ 0
      · rw [boxPoint_other _ _ _ hj]
    rw [hsplit, hc]
    have hb := abs_le.mp hcoord
    constructor <;> nlinarith [hb.1, hb.2, le_of_lt hdist]
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset
      (Metric.ball_mem_nhds (boxPoint (1/2) 0) (by norm_num : (0:ℝ) < 1/4)) hsub)

/-- Irredundancy of the upper row `x_j ≤ 1`. -/
lemma irredundant_upper (j : Fin 4) :
    ∃ x, (∀ k, k ≠ upIdx j → ⟪cubeRow k, x⟫ ≤ cubeRhs k) ∧
      cubeRhs (upIdx j) < ⟪cubeRow (upIdx j), x⟫ := by
  refine ⟨boxPoint 2 j, ?_, ?_⟩
  · intro k hk
    obtain (⟨j', rfl⟩ | ⟨j', rfl⟩) := eq_upIdx_or_lowIdx k
    · rw [inner_upper, cubeRhs_upper]
      have hne : j' ≠ j := by
        intro h; exact hk (by rw [h])
      rw [boxPoint_other _ _ _ hne]
      norm_num
    · rw [inner_lower, cubeRhs_lower]
      by_cases h : j' = j
      · subst h; rw [boxPoint_self]; norm_num
      · rw [boxPoint_other _ _ _ h]; norm_num
  · rw [inner_upper, cubeRhs_upper, boxPoint_self]; norm_num

/-- Irredundancy of the lower row `0 ≤ x_j`. -/
lemma irredundant_lower (j : Fin 4) :
    ∃ x, (∀ k, k ≠ lowIdx j → ⟪cubeRow k, x⟫ ≤ cubeRhs k) ∧
      cubeRhs (lowIdx j) < ⟪cubeRow (lowIdx j), x⟫ := by
  refine ⟨boxPoint (-1) j, ?_, ?_⟩
  · intro k hk
    obtain (⟨j', rfl⟩ | ⟨j', rfl⟩) := eq_upIdx_or_lowIdx k
    · rw [inner_upper, cubeRhs_upper]
      by_cases h : j' = j
      · subst h; rw [boxPoint_self]; norm_num
      · rw [boxPoint_other _ _ _ h]; norm_num
    · rw [inner_lower, cubeRhs_lower]
      have hne : j' ≠ j := by
        intro h; exact hk (by rw [h])
      rw [boxPoint_other _ _ _ hne]; norm_num
  · rw [inner_lower, cubeRhs_lower, boxPoint_self]; norm_num

/-- The cube is a facet presentation: full-dimensional with irredundant rows. -/
lemma cube_facet_presentation : SantosHirsch.Counter.IsFacetPresentation cubeRow cubeRhs := by
  refine ⟨cube_interior_nonempty, fun i => ?_⟩
  obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := eq_upIdx_or_lowIdx i
  · exact irredundant_upper j
  · exact irredundant_lower j

/-- `0` is a vertex of the cube. -/
lemma zero_extreme : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Set.extremePoints ℝ cube := by
  rw [extreme_cube]
  refine ⟨?_, fun j => Or.inl ?_⟩
  · rw [mem_cube]; intro j; simp
  · simp

/-- `1⁴` is a vertex of the cube. -/
lemma one_extreme : (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))) ∈ Set.extremePoints ℝ cube := by
  rw [extreme_cube]
  refine ⟨?_, fun j => Or.inr ?_⟩
  · rw [mem_cube]; intro j; rw [onePoint_apply]; norm_num
  · rw [onePoint_apply]

/-- The endpoint of an extreme segment of the cube is a vertex. -/
lemma adj_left_extreme {x y : EuclideanSpace ℝ (Fin 4)} (h : Hirsch.Adj cube x y) :
    x ∈ Set.extremePoints ℝ cube := by
  obtain ⟨hxy, hseg⟩ := h
  rw [mem_extremePoints_iff_left]
  refine ⟨hseg.subset (left_mem_segment ℝ x y), ?_⟩
  intro p hp q hq hmem
  have hx_seg : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hp_seg : p ∈ segment ℝ x y := hseg.left_mem_of_mem_openSegment hp hq hx_seg hmem
  have hq_seg : q ∈ segment ℝ x y := hseg.right_mem_of_mem_openSegment hp hq hx_seg hmem
  obtain ⟨a, b, ha, hb, hab, hp_eq⟩ := hp_seg
  obtain ⟨a', b', ha', hb', hab', hq_eq⟩ := hq_seg
  obtain ⟨u, v, hu, hv, huv, hsum⟩ := hmem
  have hsum_eq : x = (u * a + v * a') • x + (u * b + v * b') • y := by
    calc x = u • p + v • q := hsum.symm
      _ = u • (a • x + b • y) + v • (a' • x + b' • y) := by rw [hp_eq, hq_eq]
      _ = (u * a + v * a') • x + (u * b + v * b') • y := by module
  have hcd : (u * a + v * a') + (u * b + v * b') = 1 := by nlinarith
  have hd : u * b + v * b' = 0 := by
    have hc1 : 1 - (u * a + v * a') = u * b + v * b' := by linarith
    have h2 : (u * b + v * b') • x = (u * b + v * b') • y := by
      calc (u * b + v * b') • x = (1 - (u * a + v * a')) • x := by rw [hc1]
        _ = x - (u * a + v * a') • x := by rw [sub_smul, one_smul]
        _ = (u * b + v * b') • y := by
              rw [sub_eq_iff_eq_add]
              rw [add_comm] at hsum_eq
              exact hsum_eq
    by_contra hne
    have hzero : (u * b + v * b') • (x - y) = 0 := by
      rw [smul_sub, h2, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · exact hne h
    · exact hxy (sub_eq_zero.mp h)
  have hb0 : b = 0 := by nlinarith
  have ha1 : a = 1 := by linarith
  calc p = a • x + b • y := hp_eq.symm
    _ = x := by rw [ha1, hb0]; simp

/-- Adjacency is symmetric. -/
lemma adj_symm {x y : EuclideanSpace ℝ (Fin 4)} (h : Hirsch.Adj cube x y) :
    Hirsch.Adj cube y x := by
  obtain ⟨hxy, hseg⟩ := h
  refine ⟨hxy.symm, ?_⟩
  rwa [segment_symm]

/-- The other endpoint of an extreme segment of the cube is a vertex. -/
lemma adj_right_extreme {x y : EuclideanSpace ℝ (Fin 4)} (h : Hirsch.Adj cube x y) :
    y ∈ Set.extremePoints ℝ cube :=
  adj_left_extreme (adj_symm h)

/-- Adjacent cube vertices differ in exactly one coordinate. -/
lemma adj_coord {x y : EuclideanSpace ℝ (Fin 4)} (h : Hirsch.Adj cube x y) :
    ∃ j0 : Fin 4, ∀ k : Fin 4, k ≠ j0 → x k = y k := by
  obtain ⟨hxy, hseg⟩ := h
  obtain ⟨hx_cube, hx01⟩ := extreme_cube.mp (adj_left_extreme ⟨hxy, hseg⟩)
  obtain ⟨hy_cube, hy01⟩ := extreme_cube.mp (adj_right_extreme ⟨hxy, hseg⟩)
  have hex : ∃ j0 : Fin 4, x j0 ≠ y j0 := by
    by_contra hc
    push_neg at hc
    exact hxy (by rw [WithLp.ext_iff]; funext k; exact hc k)
  obtain ⟨j0, hj0⟩ := hex
  refine ⟨j0, ?_⟩
  intro i hi
  by_contra hne
  -- `i ≠ j0` and `x i ≠ y i`: both coordinates differ
  set eps : ℝ := 1/4 with heps
  have heps_pos : 0 < eps := by rw [heps]; norm_num
  have hval (k : Fin 4) : x k = 0 ∨ x k = 1 := hx01 k
  have hval' (k : Fin 4) : y k = 0 ∨ y k = 1 := hy01 k
  -- choose the perturbation direction
  set d : EuclideanSpace ℝ (Fin 4) :=
    if y i = y j0 then EuclideanSpace.single i 1 - EuclideanSpace.single j0 1
    else EuclideanSpace.single i 1 + EuclideanSpace.single j0 1 with hd
  have hd_i : d i = 1 := by
    by_cases hyy : y i = y j0
    · simp [hd, hyy, hi]
    · simp [hd, hyy, hi]
  have hd_j : d j0 = if y i = y j0 then -1 else 1 := by
    by_cases hyy : y i = y j0
    · simp [hd, hyy, hi.symm]
    · simp [hd, hyy, hi.symm]
  set m : EuclideanSpace ℝ (Fin 4) := (1/2:ℝ) • x + (1/2:ℝ) • y with hm
  set p : EuclideanSpace ℝ (Fin 4) := m + eps • d with hp
  set q : EuclideanSpace ℝ (Fin 4) := m - eps • d with hq
  have hm_cube : m ∈ cube := by
    rw [mem_cube]
    intro k
    have : m k = (1/2) * x k + (1/2) * y k := by simp [hm]
    rw [this]
    rcases hval k with h | h <;> rcases hval' k with h' | h' <;> rw [h, h'] <;> norm_num
  have hm_half : m i = 1/2 ∧ m j0 = 1/2 := by
    constructor
    · rw [show m i = (1/2) * x i + (1/2) * y i from by simp [hm]]
      rcases hval i with h | h <;> rcases hval' i with h' | h' <;>
        simp [h, h'] at hne ⊢
    · rw [show m j0 = (1/2) * x j0 + (1/2) * y j0 from by simp [hm]]
      rcases hval j0 with h | h <;> rcases hval' j0 with h' | h' <;>
        simp [h, h'] at hj0 ⊢
  have hp_cube : p ∈ cube := by
    rw [mem_cube]
    intro k
    have hp_k : p k = m k + eps * d k := by simp [hp]
    rw [hp_k]
    by_cases hki : k = i
    · subst hki
      rw [hd_i, hm_half.1, heps]
      constructor <;> norm_num
    · by_cases hkj : k = j0
      · subst hkj
        rw [hd_j, hm_half.2, heps]
        split <;> (constructor <;> norm_num)
      · have hz : d k = 0 := by
          rw [hd]
          by_cases hyy : y i = y j0
          · simp [hyy, hki, hkj]
          · simp [hyy, hki, hkj]
        rw [hz, show m k + eps * 0 = m k by ring]
        exact mem_cube.mp hm_cube k
  have hq_cube : q ∈ cube := by
    rw [mem_cube]
    intro k
    have hq_k : q k = m k - eps * d k := by simp [hq]
    rw [hq_k]
    by_cases hki : k = i
    · subst hki
      rw [hd_i, hm_half.1, heps]
      constructor <;> norm_num
    · by_cases hkj : k = j0
      · subst hkj
        rw [hd_j, hm_half.2, heps]
        split <;> (constructor <;> norm_num)
      · have hz : d k = 0 := by
          rw [hd]
          by_cases hyy : y i = y j0
          · simp [hyy, hki, hkj]
          · simp [hyy, hki, hkj]
        rw [hz, show m k - eps * 0 = m k by ring]
        exact mem_cube.mp hm_cube k
  have hm_seg : m ∈ segment ℝ x y := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hm]
  have hm_open : m ∈ openSegment ℝ p q := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hp, hq]
    module
  have hp_seg : p ∈ segment ℝ x y := hseg.left_mem_of_mem_openSegment hp_cube hq_cube hm_seg hm_open
  -- but `p` is not on the segment: coordinate comparison
  obtain ⟨a, b, ha, hb, hab, hw⟩ := hp_seg
  have hpm : p - m = (b - 1/2) • (y - x) := by
    have hpm1 : p - m = (a - 1/2) • x + (b - 1/2) • y := by
      rw [← hw, hm]
      module
    have ha1 : a - 1/2 = -(b - 1/2) := by linarith
    rw [hpm1, ha1]
    rw [neg_smul, smul_sub]
    module
  have hci : (p - m) i = eps := by
    have : p - m = eps • d := by rw [hp]; module
    rw [this]
    simp [hd_i]
  have hcj : (p - m) j0 = eps * (if y i = y j0 then -1 else 1) := by
    have : p - m = eps • d := by rw [hp]; module
    rw [this]
    simp [hd_j]
  have hsi : (p - m) i = (b - 1/2) * (y i - x i) := by
    rw [hpm]; simp
  have hsj : (p - m) j0 = (b - 1/2) * (y j0 - x j0) := by
    rw [hpm]; simp
  have hcompl : ∀ k : Fin 4, x k ≠ y k → x k = 1 - y k := by
    intro k hk
    rcases hval k with h | h <;> rcases hval' k with h' | h'
    · rw [h, h'] at hk; exact absurd rfl hk
    · rw [h, h']; norm_num
    · rw [h, h']; norm_num
    · rw [h, h'] at hk; exact absurd rfl hk
  by_cases hyy : y i = y j0
  · rw [if_pos hyy] at hcj
    have hsig : y i - x i = y j0 - x j0 := by
      rw [hcompl i hne, hcompl j0 hj0, hyy]
    rw [heps] at hci hcj
    nlinarith [hci, hcj, hsi, hsj, hsig]
  · rw [if_neg hyy] at hcj
    have hsig : y i - x i = -(y j0 - x j0) := by
      rw [hcompl i hne, hcompl j0 hj0]
      rcases hval' i with h | h <;> rcases hval' j0 with h' | h'
      · rw [h, h'] at hyy; exact absurd rfl hyy
      · rw [h, h']; norm_num
      · rw [h, h']; norm_num
      · rw [h, h'] at hyy; exact absurd rfl hyy
    rw [heps] at hci hcj
    nlinarith [hci, hcj, hsi, hsj, hsig]

/-- The Hamming weight of a `0/1` point. -/
def wt (x : EuclideanSpace ℝ (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun j : Fin 4 => x j = 1)).card

lemma wt_zero : wt (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
  simp [wt]

lemma wt_one : wt (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))) = 4 := by
  simp [wt]

/-- One step changes the weight by at most one. -/
lemma wt_step {x y : EuclideanSpace ℝ (Fin 4)}
    (h : ∃ j0 : Fin 4, ∀ k : Fin 4, k ≠ j0 → x k = y k) : wt y ≤ wt x + 1 := by
  obtain ⟨j0, hj⟩ := h
  have hsub : Finset.univ.filter (fun k : Fin 4 => y k = 1) ⊆
      insert j0 (Finset.univ.filter (fun k : Fin 4 => x k = 1)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : k = j0
    · exact Or.inl h
    · exact Or.inr (by rw [hj k h]; exact hk)
  calc wt y = (Finset.univ.filter (fun k : Fin 4 => y k = 1)).card := rfl
    _ ≤ (insert j0 (Finset.univ.filter (fun k : Fin 4 => x k = 1))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun k : Fin 4 => x k = 1)).card + 1 := Finset.card_insert_le _ _

/-- Along a walk from a vertex `u`, the `k`-th point is a vertex of weight at most `wt u + k`. -/
lemma reach_wt {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ Set.extremePoints ℝ cube) :
    ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 4)), Hirsch.Reach cube k u v →
      v ∈ Set.extremePoints ℝ cube ∧ wt v ≤ wt u + k := by
  intro k
  induction k with
  | zero =>
      intro v hv
      obtain ⟨w, hw0, hwv, -⟩ := hv
      have : v = u := hwv.symm.trans hw0
      rw [this]
      exact ⟨hu, by omega⟩
  | succ k ih =>
      intro v hv
      obtain ⟨w, hw0, hwv, hsteps⟩ := hv
      have hstep : w k = w (k + 1) ∨ Hirsch.Adj cube (w k) (w (k + 1)) :=
        hsteps k (Nat.lt_succ_self k)
      have hprev : Hirsch.Reach cube k u (w k) :=
        ⟨w, hw0, rfl, fun i hi => hsteps i (by omega)⟩
      obtain ⟨hwk_ext, hwk_wt⟩ := ih (w k) hprev
      rw [← hwv]
      rcases hstep with h | h
      · rw [← h]
        exact ⟨hwk_ext, by omega⟩
      · have hext : w (k + 1) ∈ Set.extremePoints ℝ cube := adj_right_extreme h
        have hwt : wt (w (k + 1)) ≤ wt (w k) + 1 := wt_step (adj_coord h)
        exact ⟨hext, by omega⟩

end

end HirschDim4

open HirschDim4 in
/-- **The 4-cube is Hirsch-sharp**: `[0,1]⁴` is a bounded, full-dimensional
polytope with 8 facets whose vertices `0` and `1⁴` are at graph distance `4`. -/
theorem solution :
    ∃ (a : Fin 8 → EuclideanSpace ℝ (Fin 4)) (b : Fin 8 → ℝ)
      (u v : EuclideanSpace ℝ (Fin 4)),
      Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      SantosHirsch.Counter.IsFacetPresentation a b ∧
      u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      ∀ k < 4, ¬ Hirsch.Reach (Hirsch.Hpoly a b) k u v := by
  refine ⟨cubeRow, cubeRhs, 0, WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)),
    cube_bounded, cube_facet_presentation, zero_extreme, one_extreme, ?_⟩
  intro k hk hreach
  have hwt := (reach_wt zero_extreme k _ hreach).2
  rw [wt_zero, wt_one] at hwt
  omega
