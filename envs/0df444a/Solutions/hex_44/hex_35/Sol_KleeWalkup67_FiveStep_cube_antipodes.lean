-- Prove2me | solution 1 for KleeWalkup67.FiveStep.cube_antipodes
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T09:24:57.425212+00:00
-- url     : https://prove2.me/submissions/604085e4-6fb0-484c-a174-3ade41befce7

import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

open KleeWalkup67.FiveStep
open scoped RealInnerProductSpace

namespace CubeAntipodes

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def box (d : ℕ) : Set (Space d) := {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1}

private noncomputable def signedNormal {d : ℕ} : Fin d ⊕ Fin d → Space d
  | .inl i => EuclideanSpace.single i (-1)
  | .inr i => EuclideanSpace.single i 1

private noncomputable def normal {d : ℕ} (j : Fin (d + d)) : Space d :=
  signedNormal (finSumFinEquiv.symm j)

private theorem inner_lower {d : ℕ} (i : Fin d) (z : Space d) :
    ⟪normal (finSumFinEquiv (Sum.inl i)), z⟫ = -z i := by
  rw [normal, Equiv.symm_apply_apply]
  simp [signedNormal, EuclideanSpace.inner_single_left]

private theorem inner_upper {d : ℕ} (i : Fin d) (z : Space d) :
    ⟪normal (finSumFinEquiv (Sum.inr i)), z⟫ = z i := by
  rw [normal, Equiv.symm_apply_apply]
  simp [signedNormal, EuclideanSpace.inner_single_left]

private theorem presentation_eq (d : ℕ) :
    Hirsch.Hpoly (@normal d) (fun _ => 1) = box d := by
  ext z
  constructor
  · intro hz i
    have hlo := hz (finSumFinEquiv (Sum.inl i))
    have hhi := hz (finSumFinEquiv (Sum.inr i))
    rw [inner_lower] at hlo
    rw [inner_upper] at hhi
    exact ⟨by linarith, hhi⟩
  · intro hz j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i =>
      rw [inner_lower]
      have h := (hz i).1
      linarith
    | inr i => exact (inner_upper i z).le.trans (hz i).2

private theorem facets (d : ℕ) :
    IsFacetPresentation (@normal d) (fun _ => 1) := by
  constructor
  · rw [presentation_eq]
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : Space d) (show (0 : ℝ) < 1 by norm_num)] with z hz
    intro i
    have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    exact abs_le.mp ((PiLp.norm_apply_le z i).trans h.le)
  · intro j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i =>
      refine ⟨EuclideanSpace.single i (-2), ?_, ?_⟩
      · intro k hki
        obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
        cases t with
        | inl k =>
          have h : k ≠ i := fun e => hki (by cases e; rfl)
          simp only [inner_lower, PiLp.single_apply]
          norm_num [h]
        | inr k =>
          by_cases h : k = i <;>
            simp only [inner_upper, PiLp.single_apply] <;> norm_num [h]
      · simp only [inner_lower, PiLp.single_apply]
        norm_num
    | inr i =>
      refine ⟨EuclideanSpace.single i 2, ?_, ?_⟩
      · intro k hki
        obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
        cases t with
        | inl k =>
          by_cases h : k = i <;>
            simp only [inner_lower, PiLp.single_apply] <;> norm_num [h]
        | inr k =>
          have h : k ≠ i := fun e => hki (by cases e; rfl)
          simp only [inner_upper, PiLp.single_apply]
          norm_num [h]
      · simp only [inner_upper, PiLp.single_apply]
        norm_num

private theorem bounded (d : ℕ) : Bornology.IsBounded (box d) := by
  have h := (isCompact_univ_pi (s := fun _ : Fin d => Set.Icc (-1 : ℝ) 1)
    (fun _ => isCompact_Icc)).image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  apply h.isBounded.subset
  intro z hz
  exact ⟨WithLp.ofLp z, Set.mem_univ_pi.mpr hz, rfl⟩

private theorem corner_extreme {d : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1) :
    (WithLp.toLp 2 (fun _ : Fin d => c) : Space d) ∈ (box d).extremePoints ℝ := by
  have he : c ∈ (Set.Icc (-1 : ℝ) 1).extremePoints ℝ := by
    rw [Set.extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hc
  refine ⟨fun _ => he.1, ?_⟩
  rintro p hp q hq ⟨a, b, ha, hb, hab, heq⟩
  apply PiLp.ext
  intro i
  exact he.2 (hp i) (hq i)
    ⟨a, b, ha, hb, hab, congrArg (fun z : Space d => z i) heq⟩

private theorem edge_hamming_le_one {d : ℕ} {u v : Space d} (h : Hirsch.Adj (box d) u v) :
    hammingDist (WithLp.ofLp u) (WithLp.ofLp v) ≤ 1 := by
  classical
  have hu : u ∈ box d := h.2.subset (left_mem_segment ℝ u v)
  have hv : v ∈ box d := h.2.subset (right_mem_segment ℝ u v)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' : u i ≠ v i := (Finset.mem_filter.mp hi).2
  have hj' : u j ≠ v j := (Finset.mem_filter.mp hj).2
  by_contra hij
  let p : Space d := WithLp.toLp 2 (fun k => if k = i then v k else u k)
  let q : Space d := WithLp.toLp 2 (fun k => if k = i then u k else v k)
  have hp : p ∈ box d := by
    intro k
    change (if k = i then v k else u k) ∈ _
    split
    · exact hv k
    · exact hu k
  have hq : q ∈ box d := by
    intro k
    change (if k = i then u k else v k) ∈ _
    split
    · exact hu k
    · exact hv k
  have hsum : p + q = u + v := by
    apply PiLp.ext
    intro k
    change (if k = i then v k else u k) + (if k = i then u k else v k) = u k + v k
    by_cases hk : k = i <;> simp [hk, add_comm]
  have hm : midpoint ℝ p q = midpoint ℝ u v := by
    simpa only [midpoint_eq_smul_add] using congrArg (fun t : Space d => (⅟ (2 : ℝ)) • t) hsum
  have hpseg : p ∈ segment ℝ u v :=
    h.2.left_mem_of_mem_openSegment hp hq (hm ▸ midpoint_mem_segment u v) (midpoint_mem_openSegment p q)
  obtain ⟨a, b, _, _, hab, hlin⟩ := hpseg
  have hjlin := congrArg (fun z : Space d => z j) hlin
  change a * u j + b * v j = (if j = i then v j else u j) at hjlin
  rw [if_neg (Ne.symm hij)] at hjlin
  have hzero : b * (v j - u j) = 0 := by linear_combination hjlin - u j * hab
  have hb : b = 0 := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hj'.symm)
  have ha : a = 1 := by linarith
  have hilin := congrArg (fun z : Space d => z i) hlin
  change a * u i + b * v i = (if i = i then v i else u i) at hilin
  exact hi' (by simpa [ha, hb] using hilin)

private theorem reach_hamming_le {d L : ℕ} {u v : Space d} (h : Hirsch.Reach (box d) L u v) :
    hammingDist (WithLp.ofLp u) (WithLp.ofLp v) ≤ L := by
  obtain ⟨w, hw0, hwL, hstep⟩ := h
  have bound (k : ℕ) (hk : k ≤ L) :
      hammingDist (WithLp.ofLp (w 0)) (WithLp.ofLp (w k)) ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have step : hammingDist (WithLp.ofLp (w k)) (WithLp.ofLp (w (k+1))) ≤ 1 := by
        rcases hstep k (by omega) with hs | he
        · rw [hs, hammingDist_self]
          decide
        · exact edge_hamming_le_one he
      exact (hammingDist_triangle _ _ _).trans (Nat.add_le_add prev step)
  simpa only [hw0, hwL] using bound L le_rfl

end CubeAntipodes

open CubeAntipodes

theorem solution (d : ℕ) :
    ∃ (a : Fin (d + d) → EuclideanSpace ℝ (Fin d)) (b : Fin (d + d) → ℝ),
      Hirsch.Hpoly a b = {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1} ∧
      IsFacetPresentation a b ∧ Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (-1 : ℝ))
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      ∀ L, Hirsch.Reach (Hirsch.Hpoly a b) L u v → d ≤ L := by
  refine ⟨normal, fun _ => 1, presentation_eq d, facets d, ?_⟩
  rw [presentation_eq]
  refine ⟨bounded d, corner_extreme (Or.inl rfl), corner_extreme (Or.inr rfl), ?_⟩
  intro L h
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simpa [hammingDist, hne] using reach_hamming_le h
