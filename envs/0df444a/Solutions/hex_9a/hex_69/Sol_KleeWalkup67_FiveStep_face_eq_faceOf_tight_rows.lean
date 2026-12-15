-- Prove2me | solution 1 for KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:17:09.725907+00:00
-- url     : https://prove2.me/submissions/7f6f9292-2d77-4369-bc08-7361498d5521

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span
import Theorems.hex_fd.hex_58.Thm_KleeWalkup67_FiveStep_dim_faceOf_of_subset_tightSet

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma convex_Hpoly_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left (hy i) ht
  have h3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  have hcalc : ⟪a i, s • x + t • y⟫ = s * ⟪a i, x⟫ + t * ⟪a i, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hcalc]
  linarith

lemma isClosed_Hpoly_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have hset : Hirsch.Hpoly a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
    ext x
    simp [Hirsch.Hpoly, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)

lemma convex_faceOf_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_Hpoly_gen a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2 i hi, hy.2 i hi]
  linear_combination (b i) * hst

lemma isClosed_faceOf_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsClosed (faceOf a b I) := by
  have hset : faceOf a b I = Hirsch.Hpoly a b ∩ ⋂ i ∈ I, {x | ⟪a i, x⟫ = b i} := by
    ext x
    simp [faceOf, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_Hpoly_gen a b) ?_
  exact isClosed_biInter (fun i _ => isClosed_eq (by fun_prop) continuous_const)

/-- The extreme points of a face are extreme points of the polyhedron. -/
lemma extremePoints_faceOf_subset_gen {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (I : Finset (Fin n)) :
    Set.extremePoints ℝ (faceOf a b I) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly a b) := by
  intro x hx
  obtain ⟨hxK, hxext⟩ := hx
  refine ⟨hxK.1, ?_⟩
  intro u hu v hv hopen
  obtain ⟨s, t, hs, ht, hst, hstxt⟩ := hopen
  have hxI : ∀ i ∈ I, ⟪a i, x⟫ = b i := hxK.2
  have htight : ∀ i ∈ I, ⟪a i, u⟫ = b i ∧ ⟪a i, v⟫ = b i := by
    intro i hi
    have hx' : ⟪a i, x⟫ = b i := hxI i hi
    have h1 : ⟪a i, x⟫ = s * ⟪a i, u⟫ + t * ⟪a i, v⟫ := by
      rw [← hstxt, inner_add_right, inner_smul_right, inner_smul_right]
    have hu' : ⟪a i, u⟫ ≤ b i := hu i
    have hv' : ⟪a i, v⟫ ≤ b i := hv i
    rw [hx'] at h1
    have h3 : s * ⟪a i, u⟫ + t * ⟪a i, v⟫ ≤ s * b i + t * b i := by
      have ha := mul_le_mul_of_nonneg_left hu' hs.le
      have hb := mul_le_mul_of_nonneg_left hv' ht.le
      linarith
    have h4 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
    have h5 : s * (b i - ⟪a i, u⟫) + t * (b i - ⟪a i, v⟫) = 0 := by linarith [h1, h4]
    have h6 : 0 ≤ s * (b i - ⟪a i, u⟫) := mul_nonneg hs.le (by linarith)
    have h7 : 0 ≤ t * (b i - ⟪a i, v⟫) := mul_nonneg ht.le (by linarith)
    have h8 : s * (b i - ⟪a i, u⟫) = 0 := by linarith
    have h9 : b i - ⟪a i, u⟫ = 0 := by
      rcases mul_eq_zero.mp h8 with h | h
      · exact absurd h hs.ne'
      · exact h
    have h10 : b i - ⟪a i, v⟫ = 0 := by
      have hsum : t * (b i - ⟪a i, v⟫) = 0 := by linarith
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h ht.ne'
      · exact h
    constructor <;> linarith
  have huK : u ∈ faceOf a b I := ⟨hu, fun i hi => (htight i hi).1⟩
  have hvK : v ∈ faceOf a b I := ⟨hv, fun i hi => (htight i hi).2⟩
  exact hxext huK hvK ⟨s, t, hs, ht, hst, hstxt⟩

/-- **A bounded face is cut out by the rows tight on it, and their number is its
codimension.** -/
theorem face_eq_faceOf_tight_rows_aux {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q) :
    ∃ I : Finset (Fin n), Q = faceOf a b I ∧
      (∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i) ∧ I.card = d - dim Q := by
  classical
  set I : Finset (Fin n) := Finset.univ.filter (fun i => ∀ z ∈ Q, ⟪a i, z⟫ = b i) with hIdef
  have hImem : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i := by
    intro i
    rw [hIdef]
    simp
  obtain ⟨hQne, J, hQJ⟩ := hQ
  have hJsub : ∀ i ∈ J, i ∈ I := by
    intro i hi
    exact (hImem i).mpr (fun z hz => by
      rw [hQJ] at hz
      exact hz.2 i hi)
  have hQI : Q = faceOf a b I := by
    rw [hQJ]
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, fun i hi => (hImem i).mp hi z (by rw [hQJ]; exact hz)⟩
    · intro hz
      exact ⟨hz.1, fun i hi => hz.2 i (hJsub i hi)⟩
  have hcard : I.card = d - dim Q := by
    have hQbdd : Bornology.IsBounded Q := hB.subset (fun x hx => by rw [hQJ] at hx; exact hx.1)
    have hQcomp : IsCompact Q := (Metric.isCompact_iff_isClosed_bounded).mpr
      ⟨by rw [hQJ]; exact isClosed_faceOf_gen a b J, hQbdd⟩
    have hQconv : Convex ℝ Q := by
      rw [hQJ]; exact convex_faceOf_gen a b J
    have hEne : (Set.extremePoints ℝ Q).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hcl := closure_convexHull_extremePoints hQcomp hQconv
      rw [h] at hcl
      simp at hcl
      exact hQne.ne_empty hcl.symm
    obtain ⟨v, hvQ⟩ := hEne
    have hvQmem : v ∈ Q := (mem_extremePoints.mp hvQ).1
    have hvQ' : v ∈ Set.extremePoints ℝ (faceOf a b J) := by
      rw [← hQJ]; exact hvQ
    have hvP : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) :=
      extremePoints_faceOf_subset_gen a b J hvQ'
    have hI : ∀ i ∈ I, i ∈ TightSet a b v := by
      intro i hi
      exact (hImem i).mp hi v hvQmem
    have hdim := dim_faceOf_of_subset_tightSet a b hS hvP I hI
    rw [← hQI] at hdim
    have hIle : I.card ≤ d := by
      have hsub : (I : Set (Fin n)) ⊆ TightSet a b v := by
        intro i hi
        exact hI i (by simpa using hi)
      have h1 : (I : Set (Fin n)).ncard = I.card := by simp
      have h2 : (I : Set (Fin n)).ncard ≤ (TightSet a b v).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h3 : (TightSet a b v).ncard = d := hS.2 v hvP
      omega
    omega
  exact ⟨I, hQI, hImem, hcard⟩

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **A bounded face is cut out by the rows tight on it, and their number is its
codimension.** -/
theorem solution {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : KleeWalkup67.FiveStep.IsSimple a b)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : KleeWalkup67.FiveStep.IsFace a b Q) :
    ∃ I : Finset (Fin n), Q = KleeWalkup67.FiveStep.faceOf a b I ∧
      (∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i) ∧
      I.card = d - KleeWalkup67.FiveStep.dim Q :=
  KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows_aux a b hS hB hQ
