-- Prove2me | solution 1 for KleeWalkup67.FiveStep.facetsOfFace_Hpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:19:14.085922+00:00
-- url     : https://prove2.me/submissions/20576c68-9bc1-4300-8f3d-0cf95bf61f38

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_fd.hex_35.Thm_KleeWalkup67_FiveStep_dim_faceOf_eq_one
import Theorems.hex_e5.hex_76.Thm_KleeWalkup67_FiveStep_extremePoints_faceOf_subset
import Theorems.hex_5b.hex_8d.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_of_dim_one
import Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma convex_Hpoly_ff {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have hxi : ⟪a i, x⟫ ≤ b i := hx i
  have hyi : ⟪a i, y⟫ ≤ b i := hy i
  have hcalc : ⟪a i, s • x + t • y⟫ = s * ⟪a i, x⟫ + t * ⟪a i, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hcalc]
  have h1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left hxi hs
  have h2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left hyi ht
  have h3 : s * b i + t * b i = b i := by
    have : s * b i + t * b i = (s + t) * b i := by ring
    rw [this, hst, one_mul]
  linarith

lemma isClosed_Hpoly_ff {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have hset : Hirsch.Hpoly a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
    ext x
    simp [Hirsch.Hpoly, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)

lemma convex_faceOf_ff {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_Hpoly_ff a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  have hx' : ⟪a i, x⟫ = b i := hx.2 i hi
  have hy' : ⟪a i, y⟫ = b i := hy.2 i hi
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
  linear_combination (b i) * hst

lemma isClosed_faceOf_ff {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsClosed (faceOf a b I) := by
  have hset : faceOf a b I = Hirsch.Hpoly a b ∩ ⋂ i ∈ I, {x | ⟪a i, x⟫ = b i} := by
    ext x
    simp [faceOf, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_Hpoly_ff a b) ?_
  exact isClosed_biInter (fun i _ => isClosed_eq (by fun_prop) continuous_const)

/-- A compact convex set with exactly two extreme points `a ≠ b` is the segment
`[a, b]` (Krein-Milman). -/
lemma eq_segment_of_extremePoints {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {a b : EuclideanSpace ℝ (Fin 2)}
    (hE : Set.extremePoints ℝ K = {a, b}) (hab : a ≠ b) :
    K = segment ℝ a b := by
  have hch : convexHull ℝ (Set.extremePoints ℝ K) = segment ℝ a b := by
    rw [hE, convexHull_pair]
  have hcl := closure_convexHull_extremePoints hKcomp hKconv
  rw [hch] at hcl
  have hsegcompact : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image ℝ]
    exact isCompact_Icc.image (by fun_prop)
  rw [← hcl, hsegcompact.isClosed.closure_eq]

/-- **The 1-dimensional faces of a bounded 2-dimensional facet presentation are exactly
the row faces.** -/
theorem facetsOfFace_Hpoly_eq_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    facetsOfFace c e (Hirsch.Hpoly c e) = {K | ∃ i : Fin n, K = faceOf c e {i}} := by
  classical
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := Hirsch.Hpoly c e with hQdef
  have hconvQ : Convex ℝ Q := convex_Hpoly_ff c e
  have hdimQ : dim Q = 2 := by
    have hspan : affineSpan ℝ Q = ⊤ :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hconvQ).mp hf.1
    unfold dim
    rw [hspan, AffineSubspace.direction_top, finrank_top]
    simp
  ext K
  constructor
  · intro hK
    obtain ⟨hface, hsub, hdim⟩ := hK
    obtain ⟨hneK, I, hK_eq⟩ := hface
    have hdimK : dim (faceOf c e I) = 1 := by
      rw [← hK_eq]
      omega
    have hI : I.Nonempty := by
      rcases I.eq_empty_or_nonempty with hI0 | hI
      · exfalso
        rw [hI0] at hdimK
        have hiff : faceOf c e ∅ = Q := by
          ext x
          simp [faceOf, hQdef]
        rw [hiff, hdimQ] at hdimK
        norm_num at hdimK
      · exact hI
    obtain ⟨i, hi⟩ := hI
    refine ⟨i, ?_⟩
    rw [hK_eq]
    have hsub_i : faceOf c e I ⊆ faceOf c e {i} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hx.2 j hi
    have hnexp : (Set.extremePoints ℝ (faceOf c e I)).ncard = 2 :=
      ncard_extremePoints_of_dim_one (faceOf c e I) (convex_faceOf_ff c e I)
        (isClosed_faceOf_ff c e I) (hb.subset (fun x hx => hx.1)) hdimK
    obtain ⟨a, b, hab, hSab⟩ := Set.ncard_eq_two.mp hnexp
    have hnexp_i : (Set.extremePoints ℝ (faceOf c e {i})).ncard = 2 :=
      (ncard_extremePoints_faceOf_row c e hf hb i).1
    have hsubE : ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Set.extremePoints ℝ (faceOf c e {i}) := by
      rw [← hSab]
      intro x hx
      have hxP : x ∈ Set.extremePoints ℝ Q := extremePoints_faceOf_subset c e I hx
      have hxi : x ∈ faceOf c e {i} := hsub_i hx.1
      have hmono : (faceOf c e {i}) ∩ Set.extremePoints ℝ Q ⊆
          Set.extremePoints ℝ (faceOf c e {i}) :=
        inter_extremePoints_subset_extremePoints_of_subset
          (fun (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ faceOf c e {i}) => hy.1)
      exact hmono ⟨hxi, hxP⟩
    have hEeq : Set.extremePoints ℝ (faceOf c e {i}) = {a, b} := by
      have hfin : (Set.extremePoints ℝ (faceOf c e {i})).Finite :=
        Set.finite_of_ncard_ne_zero (by rw [hnexp_i]; norm_num)
      have h := Set.eq_of_subset_of_ncard_le hsubE (by rw [hnexp_i, Set.ncard_pair hab]) hfin
      exact h.symm
    have hKcomp : IsCompact (faceOf c e I) :=
      (Metric.isCompact_iff_isClosed_bounded).mpr
        ⟨isClosed_faceOf_ff c e I, hb.subset (fun x hx => hx.1)⟩
    have hKconv : Convex ℝ (faceOf c e I) := convex_faceOf_ff c e I
    have hsegK := eq_segment_of_extremePoints hKcomp hKconv hSab hab
    have hIcomp : IsCompact (faceOf c e {i}) :=
      (Metric.isCompact_iff_isClosed_bounded).mpr
        ⟨isClosed_faceOf_ff c e {i}, hb.subset (fun x hx => hx.1)⟩
    have hIconv : Convex ℝ (faceOf c e {i}) := convex_faceOf_ff c e {i}
    have hsegI := eq_segment_of_extremePoints hIcomp hIconv hEeq hab
    rw [hsegK, ← hsegI]
  · rintro ⟨i, rfl⟩
    have hrow := ncard_extremePoints_faceOf_row c e hf hb i
    have h1 : (Set.extremePoints ℝ (faceOf c e {i})).ncard = 2 := hrow.1
    refine ⟨⟨?_, {i}, rfl⟩, fun x hx => hx.1, ?_⟩
    · have hneE : (Set.extremePoints ℝ (faceOf c e {i})).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        rw [h0] at h1
        simp at h1
      exact hneE.mono extremePoints_subset
    · rw [dim_faceOf_eq_one c e hf i, hdimQ]

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **The 1-dimensional faces of a bounded 2-dimensional facet presentation are exactly
the row faces.** -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    KleeWalkup67.FiveStep.facetsOfFace c e (Hirsch.Hpoly c e)
      = {K | ∃ i : Fin n, K = KleeWalkup67.FiveStep.faceOf c e {i}} :=
  facetsOfFace_Hpoly_eq_aux c e hf hb