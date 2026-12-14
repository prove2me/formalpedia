-- Prove2me | solution 1 for KleeWalkup67.FiveStep.ncard_extremePoints_of_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:00:30.541328+00:00
-- url     : https://prove2.me/submissions/43e413a4-f250-48c0-aea9-71130de4ae8a

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma ncard_extremePoints_real_aux {S : Set ℝ} (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hnt : S.Nontrivial) :
    (Set.extremePoints ℝ S).ncard = 2 := by
  classical
  obtain ⟨x0, hx0, y0, hy0, hxy⟩ := hnt
  have hne : S.Nonempty := ⟨x0, hx0⟩
  have hclosed : IsClosed S := hcomp.isClosed
  set m : ℝ := sInf S with hm
  set M : ℝ := sSup S with hM
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hcomp.isBounded
  have hbb : BddBelow S := by
    refine ⟨-C, ?_⟩
    intro x hx
    have h := hC hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    linarith [neg_abs_le x]
  have hBA : BddAbove S := by
    refine ⟨C, ?_⟩
    intro x hx
    have h := hC hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    linarith [le_abs_self x]
  have hmS : m ∈ S := hclosed.csInf_mem hne hbb
  have hMS : M ∈ S := hclosed.csSup_mem hne hBA
  have hm_le : ∀ x ∈ S, m ≤ x := fun x hx => csInf_le hbb hx
  have hle_M : ∀ x ∈ S, x ≤ M := fun x hx => le_csSup hBA hx
  have hmM : m < M := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact lt_of_le_of_lt (hm_le x0 hx0) (lt_of_lt_of_le h (hle_M y0 hy0))
    · exact lt_of_le_of_lt (hm_le y0 hy0) (lt_of_lt_of_le h (hle_M x0 hx0))
  have hSI : S = Set.Icc m M := by
    apply le_antisymm
    · intro x hx; exact ⟨hm_le x hx, hle_M x hx⟩
    · intro x hx
      exact hconv.ordConnected.out hmS hMS hx
  have hext : Set.extremePoints ℝ S = {m, M} := by
    ext x
    constructor
    · intro hx
      rw [mem_extremePoints_iff_forall_segment] at hx
      obtain ⟨hxS, hxext⟩ := hx
      rw [hSI] at hxS
      by_contra hxmM
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmM
      push_neg at hxmM
      have hxm : m < x := lt_of_le_of_ne hxS.1 (Ne.symm hxmM.1)
      have hxM : x < M := lt_of_le_of_ne hxS.2 hxmM.2
      set δ : ℝ := min (x - m) (M - x) / 2 with hδ
      have hmin : 0 < min (x - m) (M - x) := lt_min (by linarith) (by linarith)
      have hδpos : 0 < δ := by
        rw [hδ]; positivity
      have hδ1 : δ ≤ x - m := by
        have := min_le_left (x - m) (M - x)
        rw [hδ]; linarith
      have hδ2 : δ ≤ M - x := by
        have := min_le_right (x - m) (M - x)
        rw [hδ]; linarith
      have h1mem : x - δ ∈ S := by
        rw [hSI]; exact ⟨by linarith, by linarith⟩
      have h2mem : x + δ ∈ S := by
        rw [hSI]; exact ⟨by linarith, by linarith⟩
      have hseg : x ∈ segment ℝ (x - δ) (x + δ) := by
        rw [segment_eq_image_lineMap]
        refine ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        module
      rcases hxext (x - δ) h1mem (x + δ) h2mem hseg with h | h
      · linarith
      · linarith
    · intro hx
      rcases hx with rfl | rfl
      · rw [mem_extremePoints_iff_forall_segment]
        refine ⟨hmS, ?_⟩
        intro a ha b hb hseg
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨t, ht, hxt⟩ := hseg
        have hrep : m = (1 - t) * a + t * b := by
          rw [← hxt, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, smul_eq_mul,
            smul_eq_mul]
          ring
        have ha' : m ≤ a := hm_le a ha
        have hb'' : m ≤ b := hm_le b hb
        have hcomb : (1 - t) * (a - m) + t * (b - m) = 0 := by
          nlinarith [ht.1, ht.2]
        have hA : 0 ≤ a - m := by linarith
        have hB : 0 ≤ b - m := by linarith
        rcases eq_or_lt_of_le ht.2 with ht1 | htlt
        · right
          rw [ht1] at hrep
          linarith
        · have h1 : (1 - t) * (a - m) = 0 := by
            nlinarith [mul_nonneg ht.1 hB]
          have h2 : a - m = 0 := by
            rcases mul_eq_zero.mp h1 with h | h
            · linarith
            · exact h
          left
          linarith
      · rw [mem_extremePoints_iff_forall_segment]
        refine ⟨hMS, ?_⟩
        intro a ha b hb hseg
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨t, ht, hxt⟩ := hseg
        have hrep : M = (1 - t) * a + t * b := by
          rw [← hxt, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, smul_eq_mul,
            smul_eq_mul]
          ring
        have ha' : a ≤ M := hle_M a ha
        have hb' : b ≤ M := hle_M b hb
        have hcomb : (1 - t) * (M - a) + t * (M - b) = 0 := by
          nlinarith [ht.1, ht.2]
        have hA : 0 ≤ M - a := by linarith
        have hB : 0 ≤ M - b := by linarith
        rcases eq_or_lt_of_le ht.2 with ht1 | htlt
        · right
          rw [ht1] at hrep
          linarith
        · have h1 : (1 - t) * (M - a) = 0 := by
            nlinarith [mul_nonneg ht.1 hB]
          have h2 : M - a = 0 := by
            rcases mul_eq_zero.mp h1 with h | h
            · linarith
            · exact h
          left
          linarith
  rw [hext, Set.ncard_pair hmM.ne]

/-- **A closed convex bounded `1`-dimensional subset of `ℝ²` has exactly two extreme
points.** -/
theorem ncard_extremePoints_of_dim_one_aux {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hbdd : Bornology.IsBounded K)
    (hdim : dim K = 1) :
    (Set.extremePoints ℝ K).ncard = 2 := by
  classical
  have hD1 : Module.finrank ℝ (affineSpan ℝ K).direction = 1 := hdim
  have hne_bot : (affineSpan ℝ K).direction ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hD1
    norm_num at hD1
  obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ (affineSpan ℝ K).direction, u ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne_bot
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact hcon x hx
  have hspan : (affineSpan ℝ K).direction = ℝ ∙ u :=
    eq_span_singleton_of_mem_of_finrank_eq_one hD1 hu_mem hu_ne
  set φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (innerSL ℝ u : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) with hφ
  have hφ_apply : ∀ x, φ x = ⟪u, x⟫ := by
    intro x
    rw [hφ]
    exact innerSL_apply_apply ℝ u x
  have hinj : Set.InjOn φ K := by
    intro x hx y hy hxy
    have hmem : x -ᵥ y ∈ (affineSpan ℝ K).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) (mem_affineSpan ℝ hy)
    rw [hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hinner : ⟪u, x -ᵥ y⟫ = 0 := by
      rw [vsub_eq_sub, inner_sub_right]
      have := hxy
      rw [hφ_apply, hφ_apply] at this
      linarith
    rw [← ht, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp hinner with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
    rw [ht0, zero_smul] at ht
    exact vsub_eq_zero_iff_eq.mp ht.symm
  set S : Set ℝ := φ '' K with hS
  have hSconv : Convex ℝ S := hconv.linear_image φ
  have hScomp : IsCompact S := by
    have hKcomp : IsCompact K := by
      rw [Metric.isCompact_iff_isClosed_bounded]
      exact ⟨hclosed, hbdd⟩
    exact hKcomp.image φ.continuous_of_finiteDimensional
  have hSnt : S.Nontrivial := by
    have hKnt : K.Nontrivial := by
      by_contra hnot
      rw [Set.not_nontrivial_iff] at hnot
      have hdir : (affineSpan ℝ K).direction = ⊥ := by
        rw [direction_affineSpan, vectorSpan_eq_bot_iff_subsingleton ℝ]
        exact fun a ha b hb => hnot ha hb
      rw [hdir, finrank_bot] at hD1
      norm_num at hD1
    obtain ⟨x, hx, y, hy, hxy⟩ := hKnt
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ y, ⟨y, hy, rfl⟩, fun h => hxy (hinj hx hy h)⟩
  have hreal : (Set.extremePoints ℝ S).ncard = 2 :=
    ncard_extremePoints_real_aux hSconv hScomp hSnt
  have hcorr : Set.extremePoints ℝ S = φ '' (Set.extremePoints ℝ K) := by
    ext s
    constructor
    · intro hs
      rw [mem_extremePoints_iff_forall_segment] at hs
      obtain ⟨hsS, hsext⟩ := hs
      obtain ⟨x, hxK, rfl⟩ := hsS
      refine ⟨x, ?_, rfl⟩
      rw [mem_extremePoints_iff_forall_segment]
      refine ⟨hxK, ?_⟩
      intro a ha b hb hseg
      have hφseg : φ x ∈ segment ℝ (φ a) (φ b) := by
        rw [segment_eq_image ℝ] at hseg ⊢
        obtain ⟨θ, hθ, hθx⟩ := hseg
        refine ⟨θ, hθ, ?_⟩
        rw [← hθx]
        simp [map_add, map_smul, smul_eq_mul]
      rcases hsext (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩ hφseg with h | h
      · exact Or.inl (hinj ha hxK h)
      · exact Or.inr (hinj hb hxK h)
    · rintro ⟨x, hx, rfl⟩
      rw [mem_extremePoints_iff_forall_segment] at hx
      rw [mem_extremePoints_iff_forall_segment]
      obtain ⟨hxK, hxext⟩ := hx
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      intro a ha b hb hseg
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      rw [segment_eq_image ℝ] at hseg
      obtain ⟨θ, hθ, hθx⟩ := hseg
      have hcombK : (1 - θ) • a' + θ • b' ∈ K :=
        hconv ha' hb' (by linarith [hθ.2]) hθ.1 (by ring)
      have hxeq : x = (1 - θ) • a' + θ • b' := by
        refine hinj hxK hcombK ?_
        rw [← hθx]
        simp [map_add, map_smul, smul_eq_mul]
      have hseg' : x ∈ segment ℝ a' b' := by
        rw [segment_eq_image ℝ]
        exact ⟨θ, hθ, hxeq.symm⟩
      rcases hxext a' ha' b' hb' hseg' with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  have hnc : (φ '' (Set.extremePoints ℝ K)).ncard = (Set.extremePoints ℝ K).ncard :=
    (hinj.mono extremePoints_subset).ncard_image
  rw [← hnc, ← hcorr, hreal]

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **A closed convex bounded `1`-dimensional subset of `ℝ²` has exactly two extreme
points.** -/
theorem solution (K : Set (EuclideanSpace ℝ (Fin 2))) (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hbdd : Bornology.IsBounded K)
    (hdim : KleeWalkup67.FiveStep.dim K = 1) :
    (Set.extremePoints ℝ K).ncard = 2 :=
  ncard_extremePoints_of_dim_one_aux hconv hclosed hbdd hdim