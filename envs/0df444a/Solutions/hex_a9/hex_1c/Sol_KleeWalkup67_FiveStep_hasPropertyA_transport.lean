-- Prove2me | solution 1 for KleeWalkup67.FiveStep.hasPropertyA_transport
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:27:35.891172+00:00
-- url     : https://prove2.me/submissions/22fa9551-bcac-44e1-887c-8a1d15262efd

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_fd.hex_58.Thm_KleeWalkup67_FiveStep_dim_faceOf_of_subset_tightSet
import Theorems.hex_9a.hex_69.Thm_KleeWalkup67_FiveStep_face_eq_faceOf_tight_rows

open scoped RealInnerProductSpace Topology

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

/-- A nonempty face of a bounded polyhedron contains a vertex of the polyhedron. -/
lemma exists_vertex_of_faceOf {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b)) (J : Finset (Fin n))
    (hne : (faceOf a b J).Nonempty) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ faceOf a b J := by
  have hbdd : Bornology.IsBounded (faceOf a b J) :=
    hB.subset (fun x hx => hx.1)
  have hcomp : IsCompact (faceOf a b J) := (Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨isClosed_faceOf_gen a b J, hbdd⟩
  have hconv : Convex ℝ (faceOf a b J) := convex_faceOf_gen a b J
  have hEne : (Set.extremePoints ℝ (faceOf a b J)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl := closure_convexHull_extremePoints hcomp hconv
    rw [h] at hcl
    simp at hcl
    exact hne.ne_empty hcl.symm
  obtain ⟨v, hv⟩ := hEne
  have hvmem : v ∈ faceOf a b J := (mem_extremePoints.mp hv).1
  exact ⟨v, extremePoints_faceOf_subset_gen a b J hv, hvmem⟩

/-- A row that is tight everywhere on a nonempty face is affine on its affine hull. -/
lemma tight_on_affineSpan {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (Qne : Q.Nonempty) (I : Finset (Fin n))
    (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i) :
    ∀ i ∈ I, ∀ x ∈ affineSpan ℝ Q, ⟪a i, x⟫ = b i := by
  intro i hi x hx
  obtain ⟨z0, hz0⟩ := Qne
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ⟪a i, y⟫
      map_add' := by intro u v; simp [inner_add_right]
      map_smul' := by intro c u; simp [inner_smul_right] }
  let D : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker L
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' z0 D
  have hQH : Q ⊆ H := by
    intro z hz
    have hmem : z -ᵥ z0 ∈ D := by
      show L (z -ᵥ z0) = 0
      show ⟪a i, z -ᵥ z0⟫ = 0
      rw [vsub_eq_sub, inner_sub_right, (hI i).mp hi z hz, (hI i).mp hi z0 hz0, sub_self]
    exact AffineSubspace.mem_mk'.mpr hmem
  have hxH : x ∈ H := (affineSpan_le.mpr hQH) hx
  have hxH' : x -ᵥ z0 ∈ D := AffineSubspace.mem_mk'.mp hxH
  have h0 : ⟪a i, x -ᵥ z0⟫ = 0 := hxH'
  rw [vsub_eq_sub, inner_sub_right, (hI i).mp hi z0 hz0] at h0
  linarith

/-- **A face is cut out inside its affine hull by the rows outside its tight set.** -/
theorem eq_affineSpan_inter_rows_aux {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i) :
    Q = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) ∩
      {x | ∀ j, j ∉ I → ⟪a j, x⟫ ≤ b j} := by
  classical
  obtain ⟨hQne, J, hQJ⟩ := hQ
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB ⟨hQne, J, hQJ⟩
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  ext x
  constructor
  · intro hx
    have hxP : x ∈ Hirsch.Hpoly a b := by
      rw [hQI'] at hx
      exact hx.1
    exact ⟨subset_affineSpan ℝ Q hx, fun j _ => hxP j⟩
  · rintro ⟨hxaff, hxrows⟩
    rw [hQI']
    have hxP : x ∈ Hirsch.Hpoly a b := by
      intro j
      by_cases hj : j ∈ I
      · rw [tight_on_affineSpan a b hQne I hI j hj x hxaff]
      · exact hxrows j hj
    refine ⟨hxP, fun i hi => tight_on_affineSpan a b hQne I hI i hi x hxaff⟩


/-- A nonempty set is affinely isometric to `ℝ^m`, where `m` is the dimension of its
affine hull. -/
lemma exists_affine_isometry_of_finrank {d m : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (Qne : Q.Nonempty)
    (hd : Module.finrank ℝ (affineSpan ℝ Q).direction = m) :
    ∃ f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      Function.Injective f ∧
        (Set.range f) = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨p0, hp0⟩ := Qne
  have hp0aff : p0 ∈ affineSpan ℝ Q := subset_affineSpan ℝ Q hp0
  let D : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ Q).direction
  let b : OrthonormalBasis (Fin m) ℝ D :=
    (stdOrthonormalBasis ℝ D).reindex (finCongr hd)
  let U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] D := b.repr.symm
  let T : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometry.mk (D.subtype.comp U.toLinearMap) (by
      intro x
      have h : ‖(U x : D)‖ = ‖x‖ := U.norm_map x
      exact h)
  let f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineMap.mk (fun x => p0 + T x) T.toLinearMap (by
      intro p v
      simp only [vadd_eq_add]
      rw [map_add]
      change p0 + (T v + T p) = T v + (p0 + T p)
      abel)
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have h1 : p0 + T x = p0 + T y := hxy
    have h2 : T x = T y := add_left_cancel h1
    have h3 : ((U x : D) : EuclideanSpace ℝ (Fin d)) = ((U y : D) : EuclideanSpace ℝ (Fin d)) :=
      h2
    have h4 : U x = U y := Subtype.ext h3
    exact U.injective h4
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hmem : T y ∈ D := (U y).2
      have hsub : (p0 + T y) -ᵥ p0 = T y := by
        simp
      rw [show affineSpan ℝ Q = AffineSubspace.mk' p0 D from
        (AffineSubspace.mk'_eq hp0aff).symm]
      change f y ∈ AffineSubspace.mk' p0 D
      rw [AffineSubspace.mem_mk']
      change (p0 + T y) -ᵥ p0 ∈ D
      rw [hsub]
      exact hmem
    · intro hx
      have hmem : x -ᵥ p0 ∈ D := by
        rw [vsub_eq_sub]
        exact AffineSubspace.vsub_mem_direction hx hp0aff
      obtain ⟨y, hy⟩ := U.surjective ⟨x -ᵥ p0, hmem⟩
      refine ⟨y, ?_⟩
      have hTy : T y = x -ᵥ p0 := by
        have h : ((U y : D) : EuclideanSpace ℝ (Fin d)) = x -ᵥ p0 := by
          rw [hy]
        exact h
      show p0 + T y = x
      rw [hTy]
      simp



/-- A row that is never tight on a face is implied, on the affine hull, by the other rows
outside the tight set. -/
lemma le_of_faceOf_insert_empty {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i)
    {j : Fin n} (hjI : j ∉ I)
    (hempty : ¬ (faceOf a b (insert j I)).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ affineSpan ℝ Q)
    (hrows : ∀ k, k ∉ I → k ≠ j → ⟪a k, x⟫ ≤ b k) :
    ⟪a j, x⟫ ≤ b j := by
  classical
  by_contra hle
  rw [not_le] at hle
  obtain ⟨hQne, J, hQJ⟩ := hQ
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB ⟨hQne, J, hQJ⟩
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  have hQP : ∀ z ∈ Q, z ∈ Hirsch.Hpoly a b := by
    intro z hz
    rw [hQI'] at hz
    exact hz.1
  -- a point of Q where row j is strictly slack (exists because j is not in I)
  have hz0ex : ∃ z ∈ Q, ⟪a j, z⟫ < b j := by
    by_contra h
    rw [not_exists] at h
    apply hjI
    rw [hI j]
    intro z hz
    have h1 : ⟪a j, z⟫ ≤ b j := hQP z hz j
    have h2 : ¬ ⟪a j, z⟫ < b j := fun hlt => h z ⟨hz, hlt⟩
    exact le_antisymm h1 (not_lt.mp h2)
  obtain ⟨z0, hz0Q, hz0jlt⟩ := hz0ex
  have hz0I : ∀ i ∈ I, ⟪a i, z0⟫ = b i := fun i hi => (hI i).mp hi z0 hz0Q
  have hxI : ∀ i ∈ I, ⟪a i, x⟫ = b i :=
    fun i hi => tight_on_affineSpan a b hQne I hI i hi x hx
  -- the crossing point on the segment from z0 to x
  set D : ℝ := ⟪a j, x⟫ - ⟪a j, z0⟫ with hD
  have hDpos : 0 < D := by
    rw [hD]
    linarith
  set t : ℝ := (b j - ⟪a j, z0⟫) / D with ht
  have htpos : 0 < t := by
    rw [ht]
    exact div_pos (by linarith) hDpos
  have htlt : t < 1 := by
    rw [ht, div_lt_one hDpos]
    rw [hD]
    linarith
  set w : EuclideanSpace ℝ (Fin d) := (1 - t) • z0 + t • x with hw
  have htightj : ⟪a j, w⟫ = b j := by
    have hcalc : ⟪a j, w⟫ = (1 - t) * ⟪a j, z0⟫ + t * ⟪a j, x⟫ := by
      rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
    rw [hcalc, ht]
    field_simp
    rw [hD]
    ring
  have hcalcj : (1 - t) * ⟪ a j, z0⟫ + t * ⟪ a j, x⟫ = b j := by
    have h1 : ⟪ a j, w⟫ = (1 - t) * ⟪ a j, z0⟫ + t * ⟪ a j, x⟫ := by
      rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
    rw [← h1, htightj]
  have hwP : w ∈ Hirsch.Hpoly a b := by
    intro k
    rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
    by_cases hkI : k ∈ I
    · rw [hz0I k hkI, hxI k hkI]
      have : (1 - t) * b k + t * b k = b k := by ring
      linarith
    · by_cases hkj : k = j
      · subst hkj
        rw [hcalcj]
      · have h1 : ⟪a k, z0⟫ ≤ b k := hQP z0 hz0Q k
        have h2 : ⟪a k, x⟫ ≤ b k := hrows k hkI hkj
        have h3 : 0 ≤ 1 - t := by linarith
        have h4 : 0 ≤ t := le_of_lt htpos
        nlinarith
  have hwface : w ∈ faceOf a b (insert j I) := by
    refine ⟨hwP, fun i hi => ?_⟩
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact htightj
    · rw [hw, inner_add_right, inner_smul_right, inner_smul_right, hz0I i hi, hxI i hi]
      ring
  exact hempty ⟨w, hwface⟩



/-- Satisfaction of the facet rows (those `j ∉ I` whose `faceOf (insert j I)` is nonempty)
forces all rows outside `I` to hold. -/
lemma rows_of_facet_rows {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ affineSpan ℝ Q)
    (hKrows : ∀ k ∈ K, ⟪ a k, x⟫ ≤ b k) :
    ∀ j, j ∉ I → ⟪ a j, x⟫ ≤ b j := by
  classical
  obtain ⟨hQne, J0, hQJ0⟩ := hQ
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB ⟨hQne, J0, hQJ0⟩
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  have hQP : ∀ z ∈ Q, z ∈ Hirsch.Hpoly a b := by
    intro z hz
    rw [hQI'] at hz
    exact hz.1
  intro j hjI
  by_contra hle
  rw [not_le] at hle
  have hjK : j ∉ K := fun h => absurd hle (not_lt.mpr (hKrows j h))
  obtain ⟨z0, hz0Q⟩ := hQne
  have hQne' : Q.Nonempty := ⟨z0, hz0Q⟩
  have hz0I : ∀ i ∈ I, ⟪ a i, z0⟫ = b i := fun i hi => (hI i).mp hi z0 hz0Q
  have hxI' : ∀ i ∈ I, ⟪ a i, x⟫ = b i :=
    fun i hi => tight_on_affineSpan a b hQne' I hI i hi x hx
  -- rows in J \ K are strictly slack at z0
  have hz0slack : ∀ k, k ∉ I → k ∉ K → ⟪ a k, z0⟫ < b k := by
    intro k hkI hkK
    have hle' : ⟪ a k, z0⟫ ≤ b k := hQP z0 hz0Q k
    refine lt_of_le_of_ne hle' ?_
    intro heq
    have hmem : z0 ∈ faceOf a b (insert k I) := by
      refine ⟨hQP z0 hz0Q, fun i hi => ?_⟩
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact heq
      · exact hz0I i hi
    exact hkK ((hKfacet k).mpr ⟨hkI, ⟨z0, hmem⟩⟩)
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => k ∉ I ∧ k ∉ K ∧ b k < ⟪ a k, x⟫) with hSdef
  have hjS : j ∈ S := by
    rw [hSdef]
    simp [hjI, hjK, hle]
  have hne : S.Nonempty := ⟨j, hjS⟩
  set t : Fin n → ℝ := fun k => (b k - ⟪ a k, z0⟫) / (⟪ a k, x⟫ - ⟪ a k, z0⟫) with htdef
  have hden : ∀ k ∈ S, 0 < ⟪ a k, x⟫ - ⟪ a k, z0⟫ := by
    intro k hk
    rw [hSdef] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have := hQP z0 hz0Q k
    linarith [hk.2.2]
  have htpos : ∀ k ∈ S, 0 < t k := by
    intro k hk
    rw [htdef]
    simp only
    refine div_pos ?_ (hden k hk)
    rw [hSdef] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    linarith [hz0slack k hk.1 hk.2.1]
  have htlt1 : ∀ k ∈ S, t k < 1 := by
    intro k hk
    rw [htdef]
    simp only
    rw [div_lt_one (hden k hk)]
    rw [hSdef] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    linarith [hk.2.2]
  set τ : ℝ := S.inf' hne t with hτdef
  have hτle : ∀ k ∈ S, τ ≤ t k := fun k hk => Finset.inf'_le t hk
  have hτmem : ∃ k ∈ S, τ = t k := by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hne t
    exact ⟨k, hk, hkeq⟩
  have hτpos : 0 < τ := by
    obtain ⟨k, hk, hkτ⟩ := hτmem
    rw [hkτ]
    exact htpos k hk
  have hτlt : τ < 1 := by
    obtain ⟨k, hk, hkτ⟩ := hτmem
    rw [hkτ]
    exact htlt1 k hk
  set p : EuclideanSpace ℝ (Fin d) := τ • (x -ᵥ z0) +ᵥ z0 with hpdef
  have hpaff : p ∈ affineSpan ℝ Q :=
    AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ Q) τ
      hx (subset_affineSpan ℝ Q hz0Q) (subset_affineSpan ℝ Q hz0Q)
  have hpval : ∀ k, ⟪ a k, p⟫ = ⟪ a k, z0⟫ + τ * (⟪ a k, x⟫ - ⟪ a k, z0⟫) := by
    intro k
    rw [hpdef, vadd_eq_add, inner_add_right, inner_smul_right, vsub_eq_sub, inner_sub_right]
    ring
  have hpconv : p = (1 - τ) • z0 + τ • x := by
    rw [hpdef, vadd_eq_add, vsub_eq_sub, smul_sub]
    rw [show (1 - τ) • z0 + τ • x = z0 - τ • z0 + τ • x by
      rw [sub_smul, one_smul]]
    abel
  have hpK : ∀ k ∈ K, ⟪ a k, p⟫ ≤ b k := by
    intro k hk
    have hkP : ⟪ a k, x⟫ ≤ b k := hKrows k hk
    have h1 : ⟪ a k, z0⟫ ≤ b k := hQP z0 hz0Q k
    have h2 : 0 ≤ 1 - τ := by linarith
    have h3 : 0 ≤ τ := by linarith
    have hconv : ⟪ a k, (1 - τ) • z0 + τ • x⟫ =
        (1 - τ) * ⟪ a k, z0⟫ + τ * ⟪ a k, x⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hpconv, hconv]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_le_mul_of_nonneg_left hkP h3]
  have hpM : ∀ k, k ∉ I → k ∉ K → ⟪ a k, p⟫ ≤ b k := by
    intro k hkI hkK
    rw [hpval k]
    by_cases hkS : k ∈ S
    · have h1 : τ ≤ t k := hτle k hkS
      have hd := hden k hkS
      have hmul : τ * (⟪ a k, x⟫ - ⟪ a k, z0⟫) ≤ b k - ⟪ a k, z0⟫ := by
        have hle' : τ * (⟪ a k, x⟫ - ⟪ a k, z0⟫) ≤
            t k * (⟪ a k, x⟫ - ⟪ a k, z0⟫) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
        have h2 : t k * (⟪ a k, x⟫ - ⟪ a k, z0⟫) = b k - ⟪ a k, z0⟫ := by
          rw [htdef]
          simp only
          field_simp
        linarith
      linarith
    · have hxk : ⟪ a k, x⟫ ≤ b k := by
        by_contra h
        rw [not_le] at h
        exact hkS (by rw [hSdef]; simp [hkI, hkK, h])
      have hz0' := hz0slack k hkI hkK
      nlinarith [mul_le_mul_of_nonneg_right (show ⟪ a k, x⟫ - ⟪ a k, z0⟫ ≤
          b k - ⟪ a k, z0⟫ by linarith) (show (0 : ℝ) ≤ τ by linarith)]
  have hpQ : p ∈ Q := by
    rw [hQI']
    refine ⟨?_, fun i hi => tight_on_affineSpan a b hQne' I hI i hi p hpaff⟩
    intro k
    by_cases hkI : k ∈ I
    · rw [tight_on_affineSpan a b hQne' I hI k hkI p hpaff]
    · by_cases hkK : k ∈ K
      · exact hpK k hkK
      · exact hpM k hkI hkK
  obtain ⟨kstar, hkstar, hτeq⟩ := hτmem
  have hkstarI : kstar ∉ I := by
    rw [hSdef] at hkstar
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkstar
    exact hkstar.1
  have hkstarK : kstar ∉ K := by
    rw [hSdef] at hkstar
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkstar
    exact hkstar.2.1
  have htight : ⟪ a kstar, p⟫ = b kstar := by
    rw [hpval kstar, hτeq, htdef]
    have hd := hden kstar hkstar
    field_simp
    ring
  have hmem : p ∈ faceOf a b (insert kstar I) := by
    refine ⟨fun k => ?_, fun i hi => ?_⟩
    · by_cases hkI : k ∈ I
      · rw [tight_on_affineSpan a b hQne' I hI k hkI p hpaff]
      · by_cases hkK : k ∈ K
        · exact hpK k hkK
        · exact hpM k hkI hkK
    · rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact htight
      · exact tight_on_affineSpan a b hQne' I hI i hi p hpaff
  exact hkstarK ((hKfacet kstar).mpr ⟨hkstarI, ⟨p, hmem⟩⟩)



/-- **The rows of a face transported to its affine hull.**  `Q` becomes the polyhedron
`Hpoly c e` in `ℝ^m` cut by the facet rows `K`, under an affine injection `f` with
range `affineSpan ℝ Q`. -/
lemma exists_row_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m) :
    ∃ (k : Fin K.card → Fin n)
      (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ),
      Function.Injective k ∧
      (∀ t, k t ∈ K) ∧
      (∀ j ∈ K, ∃ t, k t = j) ∧
      Function.Injective f ∧
      (Set.range f) = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫) ∧
      (∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫) ∧
      Hirsch.Hpoly c e = f ⁻¹' Q := by
  classical
  obtain ⟨hQne, J0, hQJ0⟩ := hQ
  have hQ' : IsFace a b Q := ⟨hQne, J0, hQJ0⟩
  obtain ⟨I', hQI', hI', hc'⟩ :=
    face_eq_faceOf_tight_rows a b hS hB hQ'
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  obtain ⟨f, hfinj, hfrange⟩ := exists_affine_isometry_of_finrank hQne hdim
  have haff : ∀ x : EuclideanSpace ℝ (Fin m), f x = f.linear x +ᵥ f 0 := by
    intro x
    have h := AffineMap.map_vadd f 0 x
    simpa using h
  let k : Fin K.card → Fin n := fun t => (K.equivFin.symm t).1
  have hk_mem : ∀ t, k t ∈ K := fun t => (K.equivFin.symm t).2
  have hk_inj : Function.Injective k := by
    intro t1 t2 h
    have hsub : K.equivFin.symm t1 = K.equivFin.symm t2 := Subtype.ext h
    exact K.equivFin.symm.injective hsub
  have hk_surj : ∀ j ∈ K, ∃ t, k t = j := by
    intro j hj
    refine ⟨K.equivFin ⟨j, hj⟩, ?_⟩
    simp [k]
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := f.linear
  let L : Fin K.card → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun t => (innerSL ℝ (a (k t))).comp (LinearMap.toContinuousLinearMap T)
  let c : Fin K.card → EuclideanSpace ℝ (Fin m) :=
    fun t => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (L t)
  let e : Fin K.card → ℝ := fun t => b (k t) - ⟪ a (k t), f 0⟫
  have hc : ∀ t x, ⟪ c t, x⟫ = ⟪ a (k t), T x⟫ := by
    intro t x
    have h1 : inner ℝ (c t) x = (L t) x := InnerProductSpace.toDual_symm_apply
    rw [h1]
    simp [L, innerSL_apply_apply]
  have hstep : ∀ t x, ⟪ c t, x⟫ ≤ e t ↔ ⟪ a (k t), f x⟫ ≤ b (k t) := by
    intro t x
    have hfx : ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫ := by
      rw [haff x, vadd_eq_add, inner_add_right, hc t x]
    rw [hfx]
    have he : e t = b (k t) - ⟪ a (k t), f 0⟫ := rfl
    rw [he]
    constructor <;> intro h <;> linarith
  have hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫ := by
    intro t x
    rw [haff x, vadd_eq_add, inner_add_right, ← hc t x]
  refine ⟨k, f, c, e, hk_inj, hk_mem, hk_surj, hfinj, hfrange, hfxid, fun t => rfl, ?_⟩
  ext x
  constructor
  · intro hx
    have hKrows : ∀ k', k' ∈ K → ⟪ a k', f x⟫ ≤ b k' := by
      intro k' hk'
      obtain ⟨t, rfl⟩ := hk_surj k' hk'
      exact (hstep t x).mp (hx t)
    have hfxaff : f x ∈ affineSpan ℝ Q := by
      have h : f x ∈ Set.range f := ⟨x, rfl⟩
      rwa [hfrange] at h
    have hall : ∀ j, j ∉ I → ⟪ a j, f x⟫ ≤ b j :=
      rows_of_facet_rows a b hS hB hQ' I hI K hKfacet hfxaff hKrows
    have hmem : f x ∈ (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) ∩
        {y | ∀ j, j ∉ I → ⟪ a j, y⟫ ≤ b j} := ⟨hfxaff, hall⟩
    rwa [← eq_affineSpan_inter_rows_aux a b hS hB hQ' I hI] at hmem
  · intro hx
    rw [hQI'] at hx
    intro t
    refine (hstep t x).mpr ?_
    exact hx.1 (k t)




/-- The tight-row set of the face `faceOf (insert j I)` is `insert j I` (when
`j ∉ I` and `|I| + 1 ≤ d`). -/
lemma tightSet_faceOf_insert {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    (I : Finset (Fin n)) (hIle : I.card + 1 ≤ d)
    {j : Fin n} (hjI : j ∉ I)
    (hne : (faceOf a b (insert j I)).Nonempty) :
    ∀ i, (∀ z ∈ faceOf a b (insert j I), ⟪ a i, z⟫ = b i) ↔ i ∈ insert j I := by
  classical
  have hface : IsFace a b (faceOf a b (insert j I)) := ⟨hne, insert j I, rfl⟩
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := face_eq_faceOf_tight_rows a b hS hB hface
  obtain ⟨v, hvP, hvF⟩ := exists_vertex_of_faceOf a b hB (insert j I) hne
  have hdimF : dim (faceOf a b (insert j I)) = d - (insert j I).card :=
    dim_faceOf_of_subset_tightSet a b hS hvP (insert j I) (fun i hi => hvF.2 i hi)
  have hcard : (insert j I).card = I.card + 1 := Finset.card_insert_of_notMem hjI
  have hsub : insert j I ⊆ J := by
    intro i hi
    rw [hJ2 i]
    intro z hz
    exact hz.2 i hi
  have hJcard : J.card = (insert j I).card := by
    rw [hJ3, hdimF, hcard]
    omega
  have hJeq : insert j I = J := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro i
  have h1 : i ∈ insert j I ↔ i ∈ J := by rw [hJeq]
  exact ((hJ2 i).symm).trans h1.symm

/-- **The transported rows form a facet presentation.** -/
lemma isFacetPresentation_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (hk_inj : Function.Injective k) (hk_mem : ∀ t, k t ∈ K)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m)
    (hm : 1 ≤ m) :
    IsFacetPresentation c e := by
  classical
  obtain ⟨hQne, J0, hQJ0⟩ := hQ
  have hQ' : IsFace a b Q := ⟨hQne, J0, hQJ0⟩
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB hQ'
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  have hQP : ∀ z ∈ Q, z ∈ Hirsch.Hpoly a b := by
    intro z hz
    rw [hQI'] at hz
    exact hz.1
  have hKsub : ∀ j ∈ K, j ∉ I := fun j hj => ((hKfacet j).mp hj).1
  have hIcard : I.card = d - m := by
    have h1 : dim Q = m := hdim
    rw [← h1]
    simpa [hIeq] using hc'
  have hmd : m ≤ d := by
    rw [← hdim]
    have h1 : Module.finrank ℝ (affineSpan ℝ Q).direction ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_le (affineSpan ℝ Q).direction
    simpa using h1
  have hIle : I.card + 1 ≤ d := by omega
  refine ⟨?_, ?_⟩
  swap
  · -- irredundance of every row: push just past the facet, keeping the other rows
    intro t
    have hktK : k t ∈ K := hk_mem t
    have hktI : k t ∉ I := hKsub (k t) hktK
    have hFne : (faceOf a b (insert (k t) I)).Nonempty := ((hKfacet (k t)).mp hktK).2
    have hFtight := tightSet_faceOf_insert a b hS hB I hIle hktI hFne
    have hFface : IsFace a b (faceOf a b (insert (k t) I)) := ⟨hFne, insert (k t) I, rfl⟩
    -- (a) for every other row there is a point of the facet strictly slack at it
    have hwitness : ∀ t' : Fin K.card, t' ≠ t →
        ∃ w ∈ faceOf a b (insert (k t) I), ⟪ a (k t'), w⟫ < b (k t') := by
      intro t' ht'
      by_contra h
      rw [not_exists] at h
      -- then k t' is tight on all of the facet
      have htightall : ∀ w ∈ faceOf a b (insert (k t) I), ⟪ a (k t'), w⟫ = b (k t') := by
        intro w hw
        have h1 : ⟪ a (k t'), w⟫ ≤ b (k t') := hw.1 (k t')
        have h2 : ¬ ⟪ a (k t'), w⟫ < b (k t') := fun hlt => h w ⟨hw, hlt⟩
        exact le_antisymm h1 (not_lt.mp h2)
      have hmem : k t' ∈ insert (k t) I := (hFtight (k t')).mp htightall
      rw [Finset.mem_insert] at hmem
      rcases hmem with heq | hI'
      · exact ht' (hk_inj heq)
      · exact hKsub (k t') (hk_mem t') hI'
    -- (b) an average of witnesses lies in the facet and is strict at every other row
    let wj : Fin K.card → EuclideanSpace ℝ (Fin d) :=
      fun t' => if h : t' ≠ t then Classical.choose (hwitness t' h) else 0
    have hwj : ∀ t' (h : t' ≠ t), wj t' = Classical.choose (hwitness t' h) := by
      intro t' h
      simp only [wj, dif_pos h]
    have hwj_mem : ∀ t' (h : t' ≠ t), wj t' ∈ faceOf a b (insert (k t) I) := by
      intro t' h
      rw [hwj t' h]
      exact (Classical.choose_spec (hwitness t' h)).1
    have hwj_lt : ∀ t' (h : t' ≠ t), ⟪ a (k t'), wj t'⟫ < b (k t') := by
      intro t' h
      rw [hwj t' h]
      exact (Classical.choose_spec (hwitness t' h)).2
    -- the average over all t' ≠ t
    set T : Finset (Fin K.card) := Finset.univ.erase t with hTdef
    have hTmem : ∀ t', t' ∈ T ↔ t' ≠ t := by
      intro t'
      rw [hTdef]
      simp
    have hwex : ∃ w ∈ faceOf a b (insert (k t) I),
        ∀ t' : Fin K.card, t' ≠ t → ⟪ a (k t'), w⟫ < b (k t') := by
      by_cases hT : T.Nonempty
      · have hTpos : (0 : ℝ) < (T.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hT
        have hsumw : (∑ t' ∈ T, (T.card : ℝ)⁻¹) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hne : (T.card : ℝ) ≠ 0 := by
            exact_mod_cast (Finset.card_ne_zero.mpr hT)
          field_simp
        refine ⟨∑ t' ∈ T, (T.card : ℝ)⁻¹ • wj t', ?_, ?_⟩
        · have hconv : Convex ℝ (faceOf a b (insert (k t) I)) := convex_faceOf_gen a b _
          refine hconv.sum_mem (fun t' _ => le_of_lt (inv_pos.mpr hTpos)) hsumw (fun t' ht' => ?_)
          exact hwj_mem t' ((hTmem t').mp ht')
        · intro t'' ht''
          have ht''T : t'' ∈ T := (hTmem t'').mpr ht''
          have hpos : (0 : ℝ) < (T.card : ℝ)⁻¹ := inv_pos.mpr hTpos
          have hsumlt : ∑ t' ∈ T, ⟪ a (k t''), wj t'⟫ < ∑ t' ∈ T, b (k t'') := by
            refine Finset.sum_lt_sum (fun t' ht' => ?_) ⟨t'', ht''T, ?_⟩
            · have ht'ne : t' ≠ t := (hTmem t').mp ht'
              exact (hwj_mem t' ht'ne).1 (k t'')
            · exact hwj_lt t'' ht''
          have hval : ⟪ a (k t''), ∑ t' ∈ T, (T.card : ℝ)⁻¹ • wj t'⟫ =
              (T.card : ℝ)⁻¹ * (∑ t' ∈ T, ⟪ a (k t''), wj t'⟫) := by
            rw [inner_sum]
            simp only [inner_smul_right]
            rw [Finset.mul_sum]
          have hb : ∑ t' ∈ T, b (k t'') = (T.card : ℝ) * b (k t'') := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [hval]
          have h2 : (T.card : ℝ)⁻¹ * (∑ t' ∈ T, ⟪ a (k t''), wj t'⟫) <
              (T.card : ℝ)⁻¹ * ((T.card : ℝ) * b (k t'')) := by
            refine mul_lt_mul_of_pos_left ?_ hpos
            rw [← hb]
            exact hsumlt
          have h3 : (T.card : ℝ)⁻¹ * ((T.card : ℝ) * b (k t'')) = b (k t'') := by
            have hne : (T.card : ℝ) ≠ 0 := ne_of_gt hTpos
            field_simp
          linarith [h2, h3]
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        obtain ⟨w, hw⟩ := hFne
        exact ⟨w, hw, fun t' ht' => absurd ((hTmem t').mpr ht') (by rw [hT]; simp)⟩
    obtain ⟨w, hwF, hwlt⟩ := hwex
    -- a point of Q strictly slack at k t
    have hzex : ∃ z ∈ Q, ⟪ a (k t), z⟫ < b (k t) := by
      by_contra h
      rw [not_exists] at h
      apply hktI
      rw [hI (k t)]
      intro z hz
      have h1 : ⟪ a (k t), z⟫ ≤ b (k t) := hQP z hz (k t)
      have h2 : ¬ ⟪ a (k t), z⟫ < b (k t) := fun hlt => h z ⟨hz, hlt⟩
      exact le_antisymm h1 (not_lt.mp h2)
    obtain ⟨z, hzQ, hzlt⟩ := hzex
    have hwaff : w ∈ affineSpan ℝ Q := by
      have hwQ : w ∈ Q := by
        rw [hQI']
        exact ⟨hwF.1, fun i hi => hwF.2 i (Finset.mem_insert_of_mem hi)⟩
      exact subset_affineSpan ℝ Q hwQ
    have hvdir : w -ᵥ z ∈ (affineSpan ℝ Q).direction :=
      AffineSubspace.vsub_mem_direction (k := ℝ) hwaff (subset_affineSpan ℝ Q hzQ)
    have hvpos : 0 < ⟪ a (k t), w -ᵥ z⟫ := by
      rw [vsub_eq_sub, inner_sub_right,
        hwF.2 (k t) (Finset.mem_insert_self (k t) I)]
      linarith
    -- a small positive step size preserving the other rows
    set K' : Finset (Fin K.card) := Finset.univ.erase t with hK'def
    have hK'mem : ∀ t', t' ∈ K' ↔ t' ≠ t := by
      intro t'
      rw [hK'def]
      simp
    have hδex : ∃ δ : ℝ, 0 < δ ∧ ∀ t' : Fin K.card, t' ≠ t →
        ⟪ a (k t'), w⟫ + δ * ⟪ a (k t'), w -ᵥ z⟫ ≤ b (k t') := by
      have hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ t' ∈ K',
          δ * |⟪ a (k t'), w -ᵥ z⟫| ≤ b (k t') - ⟪ a (k t'), w⟫ := by
        by_cases hK'' : K'.Nonempty
        · have htermpos : ∀ t' ∈ K', 0 <
              (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1) := by
            intro t' ht'
            have hne : t' ≠ t := (hK'mem t').mp ht'
            exact div_pos (by linarith [hwlt t' hne]) (by positivity)
          refine ⟨min 1 (K'.inf' hK'' (fun t' =>
              (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1))), ?_, ?_⟩
          · refine lt_min one_pos ?_
            rw [Finset.lt_inf'_iff]
            intro t' ht'
            exact htermpos t' ht'
          · intro t' ht'
            have hle1 : (min 1 (K'.inf' hK'' (fun t' =>
                (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1)))) ≤
                (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1) :=
              le_trans (min_le_right _ _) (Finset.inf'_le _ ht')
            have hpos : 0 < |⟪ a (k t'), w -ᵥ z⟫| + 1 := by positivity
            have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt hpos)
            have hcancel : (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1) *
                (|⟪ a (k t'), w -ᵥ z⟫| + 1) = b (k t') - ⟪ a (k t'), w⟫ := by
              rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
            rw [hcancel] at hmul
            have hnn : 0 ≤ min 1 (K'.inf' hK'' (fun t' =>
                (b (k t') - ⟪ a (k t'), w⟫) / (|⟪ a (k t'), w -ᵥ z⟫| + 1))) :=
              le_of_lt (lt_min one_pos (by rw [Finset.lt_inf'_iff]; exact htermpos))
            nlinarith [abs_nonneg ⟪ a (k t'), w -ᵥ z⟫]
        · refine ⟨1, one_pos, ?_⟩
          intro t' ht'
          exact absurd ht' (by
            rw [Finset.not_nonempty_iff_eq_empty.mp hK'']
            simp)
      obtain ⟨δ, hδpos, hδle⟩ := hsmall
      refine ⟨δ, hδpos, ?_⟩
      intro t' ht'
      have hle := hδle t' ((hK'mem t').mpr ht')
      have h1 : δ * ⟪ a (k t'), w -ᵥ z⟫ ≤ δ * |⟪ a (k t'), w -ᵥ z⟫| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hδpos)
      linarith
    obtain ⟨δ, hδpos, hδstep⟩ := hδex
    let x : EuclideanSpace ℝ (Fin d) := w + δ • (w -ᵥ z)
    have hxaff : x ∈ affineSpan ℝ Q := by
      have hmem : δ • (w -ᵥ z) ∈ (affineSpan ℝ Q).direction :=
        (affineSpan ℝ Q).direction.smul_mem δ hvdir
      have := AffineSubspace.vadd_mem_of_mem_direction hmem hwaff
      simpa [x, vadd_eq_add, add_comm] using this
    have hxrange : x ∈ Set.range f := by
      rw [hfrange]
      exact hxaff
    obtain ⟨y, hy⟩ := hxrange
    refine ⟨y, ?_, ?_⟩
    · intro t' ht'
      have h1 : ⟪ a (k t'), f y⟫ ≤ b (k t') := by
        rw [hy]
        have h2 := hδstep t' ht'
        rw [show x = w + δ • (w -ᵥ z) from rfl, inner_add_right, inner_smul_right]
        exact h2
      linarith [hfxid t' y, he t', h1]
    · have h1 : b (k t) < ⟪ a (k t), f y⟫ := by
        rw [hy]
        have h2 : ⟪ a (k t), x⟫ = ⟪ a (k t), w⟫ + δ * ⟪ a (k t), w -ᵥ z⟫ := by
          rw [show x = w + δ • (w -ᵥ z) from rfl, inner_add_right, inner_smul_right]
        rw [h2, hwF.2 (k t) (Finset.mem_insert_self (k t) I)]
        have : 0 < δ * ⟪ a (k t), w -ᵥ z⟫ := mul_pos hδpos hvpos
        linarith
      linarith [hfxid t y, he t, h1]
  · -- nonempty interior
    set J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ∉ I) with hJdef
    by_cases hJne : J.Nonempty
    · have hstrict : ∀ j ∈ J, ∃ z ∈ Q, ⟪ a j, z⟫ < b j := by
        intro j hj
        rw [hJdef] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra h
        rw [not_exists] at h
        apply hj
        rw [hI j]
        intro z hz
        have h1 : ⟪ a j, z⟫ ≤ b j := hQP z hz j
        have h2 : ¬ ⟪ a j, z⟫ < b j := fun hlt => h z ⟨hz, hlt⟩
        exact le_antisymm h1 (not_lt.mp h2)
      let zj : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun j => if h : j ∈ J then Classical.choose (hstrict j h) else 0
      have hzjQ : ∀ j ∈ J, zj j ∈ Q := by
        intro j hj
        have h := Classical.choose_spec (hstrict j hj)
        simpa [zj, hj] using h.1
      have hzjlt : ∀ j ∈ J, ⟪ a j, zj j⟫ < b j := by
        intro j hj
        have h := Classical.choose_spec (hstrict j hj)
        simpa [zj, hj] using h.2
      have hJpos : (0 : ℝ) < (J.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hJne
      let w : Fin n → ℝ := fun _ => (J.card : ℝ)⁻¹
      have hw : ∀ j ∈ J, 0 ≤ w j := fun j _ => by
        exact le_of_lt (inv_pos.mpr hJpos)
      have hwsum : ∑ j ∈ J, w j = 1 := by
        change (∑ j ∈ J, (J.card : ℝ)⁻¹) = 1
        rw [Finset.sum_const, nsmul_eq_mul]
        have hne : (J.card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_ne_zero.mpr hJne)
        field_simp
      let z : EuclideanSpace ℝ (Fin d) := ∑ j ∈ J, w j • zj j
      -- z satisfies all rows outside I strictly
      have hzlt : ∀ j ∈ J, ⟪ a j, z⟫ < b j := by
        intro j hj
        have hpos : (0 : ℝ) < (J.card : ℝ)⁻¹ := inv_pos.mpr hJpos
        have hsum : ∑ j' ∈ J, ⟪ a j, zj j'⟫ < ∑ j' ∈ J, b j := by
          refine Finset.sum_lt_sum (fun j' hj' => hQP (zj j') (hzjQ j' hj') j) ?_
          exact ⟨j, hj, hzjlt j hj⟩
        have hb : ∑ j' ∈ J, b j = (J.card : ℝ) * b j := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hval : ⟪ a j, z⟫ = (J.card : ℝ)⁻¹ * (∑ j' ∈ J, ⟪ a j, zj j'⟫) := by
          rw [show z = ∑ j' ∈ J, (J.card : ℝ)⁻¹ • zj j' from rfl]
          rw [inner_sum]
          simp only [inner_smul_right]
          rw [Finset.mul_sum]
        rw [hval]
        have h2 : (J.card : ℝ)⁻¹ * (∑ j' ∈ J, ⟪ a j, zj j'⟫) <
            (J.card : ℝ)⁻¹ * ((J.card : ℝ) * b j) := by
          refine mul_lt_mul_of_pos_left ?_ hpos
          rw [← hb]
          exact hsum
        have h3 : (J.card : ℝ)⁻¹ * ((J.card : ℝ) * b j) = b j := by
          have hne : (J.card : ℝ) ≠ 0 := ne_of_gt hJpos
          field_simp
        linarith [h2, h3]
      -- z ∈ Q
      have haffz : z ∈ affineSpan ℝ Q := by
        have hconv : Convex ℝ (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) :=
          AffineSubspace.convex _
        exact hconv.sum_mem hw hwsum (fun j hj => subset_affineSpan ℝ Q (hzjQ j hj))
      have hzQ : z ∈ Q := by
        have hmem : z ∈ (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))) ∩
            {y | ∀ j, j ∉ I → ⟪ a j, y⟫ ≤ b j} := by
          refine ⟨haffz, fun j hj => ?_⟩
          exact le_of_lt (hzlt j (by rw [hJdef]; simp [hj]))
        rwa [← eq_affineSpan_inter_rows_aux a b hS hB hQ' I hI] at hmem
      -- the preimage point
      have hzrange : z ∈ Set.range f := by
        rw [hfrange]
        exact subset_affineSpan ℝ Q hzQ
      obtain ⟨y0, hy0⟩ := hzrange
      have hy0strict : ∀ t, ⟪ c t, y0⟫ < e t := by
        intro t
        have hktJ : k t ∈ J := by
          rw [hJdef]
          simp [hKsub (k t) (hk_mem t)]
        have h1 : ⟪ a (k t), f y0⟫ < b (k t) := by
          rw [hy0]
          exact hzlt (k t) hktJ
        linarith [hfxid t y0, he t, h1]
      -- openness of the strict half-spaces
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ t, ⟪ c t, y⟫ < e t} := by
        have hset : {y : EuclideanSpace ℝ (Fin m) | ∀ t, ⟪ c t, y⟫ < e t} =
            ⋂ t, {y : EuclideanSpace ℝ (Fin m) | ⟪ c t, y⟫ < e t} := by
          ext y
          simp
        rw [hset]
        exact isOpen_iInter_of_finite (fun t => isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hmemO : y0 ∈ {y : EuclideanSpace ℝ (Fin m) | ∀ t, ⟪ c t, y⟫ < e t} :=
        hy0strict
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y0 hmemO
      refine ⟨y0, ?_⟩
      rw [mem_interior_iff_mem_nhds]
      have hnb : Metric.ball y0 ε ∈ 𝓝 y0 := Metric.ball_mem_nhds y0 hε
      refine Filter.mem_of_superset hnb ?_
      intro y hy
      have hy' : ∀ t, ⟪ c t, y⟫ < e t := hball hy
      exact fun t => le_of_lt (hy' t)
    · -- K is empty, so the polyhedron is all of R^m
      rw [Finset.not_nonempty_iff_eq_empty] at hJne
      have hKempty : K = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hjI : j ∉ I := hKsub j hj
        have hmem : j ∈ J := by
          rw [hJdef]
          simp [hjI]
        rw [hJne] at hmem
        exact absurd hmem (by simp)
      have hH : Hirsch.Hpoly c e = Set.univ := by
        ext x
        simp only [Hirsch.Hpoly, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro t
        exact absurd (hk_mem t) (by rw [hKempty]; simp)
      refine ⟨0, ?_⟩
      rw [mem_interior_iff_mem_nhds, hH]
      exact Filter.univ_mem



/-- An injective affine map sends bounded sets back to bounded sets. -/
lemma isBounded_of_injective_affine {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    {S : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded Q) (hmap : ∀ y ∈ S, f y ∈ Q) :
    Bornology.IsBounded S := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp hB
  have haff : ∀ z : EuclideanSpace ℝ (Fin m), f z = f 0 + f.linear z := by
    intro z
    have h := AffineMap.map_vadd f 0 z
    simpa [add_comm] using h
  have hTinj : Function.Injective f.linear := by
    intro x y hxy
    apply hfinj
    rw [haff x, haff y, hxy]
  have hT : Function.Injective (LinearMap.toContinuousLinearMap f.linear) := by
    simpa using hTinj
  have hclosed : IsClosed (Set.range (LinearMap.toContinuousLinearMap f.linear :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
    have h1 : IsClosed (((LinearMap.range f.linear : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := Submodule.closed_of_finiteDimensional _
    convert h1 using 1
    ext x
    simp
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hT hclosed
  have hKdist : ∀ x y : EuclideanSpace ℝ (Fin m),
      dist x y ≤ (K : ℝ) * dist (f.linear x) (f.linear y) := by
    intro x y
    exact (antilipschitzWith_iff_le_mul_dist.mp hK) x y
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mpr
    ⟨(K : ℝ) * (R + ‖f 0‖), ?_⟩
  intro y hy
  have hfy : f y ∈ Q := hmap y hy
  have hfynorm : ‖f y‖ ≤ R := by
    have hmem := hR hfy
    simpa using hmem
  have hdiff : f.linear y = f y - f 0 := by
    rw [haff y]
    abel
  have hlin : ‖f.linear y‖ ≤ R + ‖f 0‖ := by
    rw [hdiff]
    have h1 : ‖f y - f 0‖ ≤ ‖f y‖ + ‖f 0‖ := norm_sub_le _ _
    linarith
  have hbound : dist y 0 ≤ (K : ℝ) * dist (f.linear y) (f.linear 0) := hKdist y 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hbound
  rw [Metric.mem_closedBall, dist_zero_right]
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := by positivity
  calc ‖y‖ ≤ (K : ℝ) * ‖f.linear y‖ := hbound
    _ ≤ (K : ℝ) * (R + ‖f 0‖) := by
        exact mul_le_mul_of_nonneg_left hlin hKnn

/-- An injective affine map identifies the extreme points of the base set with those of
its image, for sets matched by `hmap`. -/
lemma extremePoints_map_iff {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    {S : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hmap : ∀ y, f y ∈ Q ↔ y ∈ S)
    (hsurj : ∀ x, x ∈ Q → ∃ y, f y = x)
    (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ Set.extremePoints ℝ S ↔ f y ∈ Set.extremePoints ℝ Q := by
  classical
  have haff : ∀ z : EuclideanSpace ℝ (Fin m), f z = f 0 + f.linear z := by
    intro z
    have h := AffineMap.map_vadd f 0 z
    simpa [add_comm] using h
  have hTinj : Function.Injective f.linear := by
    intro x y hxy
    apply hfinj
    rw [haff x, haff y, hxy]
  -- open segments transfer both ways
  have hseg : ∀ y1 y2 : EuclideanSpace ℝ (Fin m),
      y ∈ openSegment ℝ y1 y2 → f y ∈ openSegment ℝ (f y1) (f y2) := by
    intro y1 y2 hmem
    obtain ⟨s, t, hs, ht, hst, hxy⟩ := hmem
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have hlin : f (s • y1 + t • y2) = s • f y1 + t • f y2 := by
      rw [haff (s • y1 + t • y2), haff y1, haff y2, map_add, map_smul, map_smul,
        smul_add, smul_add]
      have hsum : s • f 0 + t • f 0 = f 0 := by
        rw [← add_smul, hst, one_smul]
      calc f 0 + (s • f.linear y1 + t • f.linear y2)
          = (s • f 0 + t • f 0) + (s • f.linear y1 + t • f.linear y2) := by rw [hsum]
        _ = (s • f 0 + s • f.linear y1) + (t • f 0 + t • f.linear y2) := by abel
    rw [← hxy, hlin]
  have hsegb : ∀ y1 y2 : EuclideanSpace ℝ (Fin m),
      f y ∈ openSegment ℝ (f y1) (f y2) → y ∈ openSegment ℝ y1 y2 := by
    intro y1 y2 hmem
    obtain ⟨s, t, hs, ht, hst, hxy⟩ := hmem
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h1 : f y = s • f y1 + t • f y2 := hxy.symm
    have h2 : s • f y1 + t • f y2 = f 0 + (s • f.linear y1 + t • f.linear y2) := by
      rw [haff y1, haff y2, smul_add, smul_add]
      have hsum : s • f 0 + t • f 0 = f 0 := by
        rw [← add_smul, hst, one_smul]
      calc (s • f 0 + s • f.linear y1) + (t • f 0 + t • f.linear y2)
          = (s • f 0 + t • f 0) + (s • f.linear y1 + t • f.linear y2) := by abel
        _ = f 0 + (s • f.linear y1 + t • f.linear y2) := by rw [hsum]
    have h3 : f.linear y = s • f.linear y1 + t • f.linear y2 := by
      have h4 : f 0 + f.linear y = f 0 + (s • f.linear y1 + t • f.linear y2) := by
        rw [← haff y, h1, h2]
      exact add_left_cancel h4
    have hT : f.linear y = f.linear (s • y1 + t • y2) := by
      rw [h3, map_add, map_smul, map_smul]
    exact (hTinj hT).symm
  rw [mem_extremePoints, mem_extremePoints]
  constructor
  · rintro ⟨hyS, hyext⟩
    have hyQ : f y ∈ Q := (hmap y).mpr hyS
    refine ⟨hyQ, fun x1 hx1 x2 hx2 hmem => ?_⟩
    obtain ⟨y1, rfl⟩ := hsurj x1 hx1
    obtain ⟨y2, rfl⟩ := hsurj x2 hx2
    have hy1S : y1 ∈ S := (hmap y1).mp hx1
    have hy2S : y2 ∈ S := (hmap y2).mp hx2
    obtain ⟨e1, e2⟩ := hyext y1 hy1S y2 hy2S (hsegb y1 y2 hmem)
    exact ⟨congrArg f e1, congrArg f e2⟩
  · rintro ⟨hyQ, hyext⟩
    have hyS : y ∈ S := (hmap y).mp hyQ
    refine ⟨hyS, fun y1 hy1 y2 hy2 hmem => ?_⟩
    have hq1 : f y1 ∈ Q := (hmap y1).mpr hy1
    have hq2 : f y2 ∈ Q := (hmap y2).mpr hy2
    obtain ⟨e1, e2⟩ := hyext (f y1) hq1 (f y2) hq2 (hseg y1 y2 hmem)
    exact ⟨hfinj e1, hfinj e2⟩


/-- **Simplicity transfers to the transported presentation.** -/
lemma isSimple_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n) (hk_inj : Function.Injective k)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m) :
    IsSimple c e := by
  classical
  obtain ⟨hQne, J0, hQJ0⟩ := hQ
  have hQ' : IsFace a b Q := ⟨hQne, J0, hQJ0⟩
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB hQ'
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI'
  have hIcard : I.card = d - m := by
    have h1 : dim Q = m := hdim
    rw [← h1]
    simpa [hIeq] using hc'
  have hKsub : ∀ j ∈ K, j ∉ I := fun j hj => ((hKfacet j).mp hj).1
  have hsurj : ∀ x, x ∈ Q → ∃ y, f y = x := by
    intro x hx
    have hxr : x ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hx
    exact hxr
  have hmap : ∀ y, f y ∈ Q ↔ y ∈ Hirsch.Hpoly c e := by
    intro y
    rw [hHpoly]
    simp
  have hQP : ∀ z ∈ Q, z ∈ Hirsch.Hpoly a b := by
    intro z hz
    rw [hQI'] at hz
    exact hz.1
  -- for z ∈ Q the affine-hull memberships
  have hzrange : ∀ z, z ∈ Q → z ∈ Set.range f := by
    intro z hz
    rw [hfrange]
    exact subset_affineSpan ℝ Q hz
  constructor
  · -- a vertex
    obtain ⟨v, hvP, hvF⟩ := exists_vertex_of_faceOf a b hB I (by
      rw [← hQI']; exact hQne)
    have hvQ : v ∈ Q := by rw [hQI']; exact hvF
    have hvQext : v ∈ Set.extremePoints ℝ Q := by
      refine ⟨hvQ, fun x₁ hx₁ x₂ hx₂ hmem => ?_⟩
      have hx₁P : x₁ ∈ Hirsch.Hpoly a b := hQP x₁ hx₁
      have hx₂P : x₂ ∈ Hirsch.Hpoly a b := hQP x₂ hx₂
      exact ((mem_extremePoints.mp hvP).2 x₁ hx₁P x₂ hx₂P hmem).1
    obtain ⟨y, hy⟩ := hsurj v hvQ
    refine ⟨y, ?_⟩
    rw [extremePoints_map_iff f hfinj hmap hsurj y]
    rw [hy]
    exact hvQext
  · -- the count
    intro y hy
    have hyH : y ∈ Hirsch.Hpoly c e := hy.1
    have hyQ : f y ∈ Q := (hmap y).mpr hyH
    have hzQext : f y ∈ Set.extremePoints ℝ Q :=
      (extremePoints_map_iff f hfinj hmap hsurj y).mp hy
    have hzQeq : f y ∈ Set.extremePoints ℝ (faceOf a b I) := by
      rw [← hQI']
      exact hzQext
    have hzP : f y ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) :=
      extremePoints_faceOf_subset_gen a b I hzQeq
    have hTcard : (TightSet a b (f y)).ncard = d := hS.2 (f y) hzP
    have hchar : ∀ i : Fin n, i ∈ I → ⟪ a i, f y⟫ = b i := by
      intro i hi
      exact tight_on_affineSpan a b hQne I hI i hi (f y) (subset_affineSpan ℝ Q hyQ)
    -- the tight-set identification on the K rows
    have htight : ∀ t : Fin K.card,
        (⟪ c t, y⟫ = e t) ↔ (k t ∈ TightSet a b (f y)) := by
      intro t
      have h1 : ⟪ c t, y⟫ + ⟪ a (k t), f 0⟫ = ⟪ a (k t), f y⟫ := by
        rw [hfxid t y]
      constructor
      · intro h
        show ⟪ a (k t), f y⟫ = b (k t)
        rw [← h1, h, he t]
        ring
      · intro h
        rw [he t]
        have h2 : ⟪ c t, y⟫ = ⟪ a (k t), f y⟫ - ⟪ a (k t), f 0⟫ := by
          rw [← h1]
          ring
        rw [h2]
        show ⟪ a (k t), f y⟫ - ⟪ a (k t), f 0⟫ =
          b (k t) - ⟪ a (k t), f 0⟫
        rw [h]
    -- count through k
    set T : Finset (Fin n) := (TightSet a b (f y)).toFinset with hTdef
    have hTmem : ∀ j, j ∈ T ↔ j ∈ TightSet a b (f y) := fun j => by
      rw [hTdef]; simp
    have hTcard' : T.card = d := by
      have h1 : ((T : Finset (Fin n)) : Set (Fin n)) = TightSet a b (f y) := by
        ext j
        simp [hTmem j]
      have h2 : T.card = (TightSet a b (f y)).ncard := by
        rw [← Set.ncard_coe_finset T, h1]
      rw [h2, hTcard]
    rw [show TightSet c e y =
        ((Finset.univ.filter (fun t : Fin K.card => ⟪ c t, y⟫ = e t)) : Set (Fin K.card)) from by
      ext t
      simp [TightSet], Set.ncard_coe_finset]
    have hfil : Finset.univ.filter (fun t : Fin K.card => ⟪ c t, y⟫ = e t) =
        Finset.univ.filter (fun t : Fin K.card => k t ∈ T) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htight t, hTmem (k t)]
    rw [hfil]
    -- T = I ∪ (T ∩ K)
    have hIinT : I ⊆ T := by
      intro i hi
      rw [hTmem i]
      show ⟪ a i, f y⟫ = b i
      exact hchar i hi
    have hTeq : T = I ∪ (T ∩ K) := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_union]
        by_cases hjI : j ∈ I
        · exact Or.inl hjI
        · right
          have hjT' : ⟪ a j, f y⟫ = b j := (hTmem j).mp hj
          have hmemf : f y ∈ faceOf a b (insert j I) := by
            refine ⟨hQP (f y) hyQ, fun i hi => ?_⟩
            rw [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · exact hjT'
            · exact hchar i hi
          have hmemK : j ∈ K := (hKfacet j).mpr ⟨hjI, ⟨f y, hmemf⟩⟩
          exact Finset.mem_inter.mpr ⟨hj, hmemK⟩
      · intro hj
        rw [Finset.mem_union] at hj
        rcases hj with h | h
        · exact hIinT h
        · exact (Finset.mem_inter.mp h).1
    have hdisj : Disjoint I (T ∩ K) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hKsub j (Finset.mem_inter.mp hj2).2 hj1
    have hmd : m ≤ d := by
      rw [← hdim]
      have h1 : Module.finrank ℝ (affineSpan ℝ Q).direction ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.finrank_le (affineSpan ℝ Q).direction
      simpa using h1
    have hcard_split : T.card = I.card + (T ∩ K).card := by
      conv_lhs => rw [hTeq]
      rw [Finset.card_union_of_disjoint hdisj]
    have hTK : (T ∩ K).card = m := by omega
    -- the filter has the cardinality of T ∩ K
    have himg : (Finset.univ.filter (fun t : Fin K.card => k t ∈ T)).image k = T ∩ K := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, hk_mem t⟩
      · rintro ⟨hjT, hjK⟩
        obtain ⟨t, ht⟩ := hk_surj j hjK
        exact ⟨t, ⟨by rw [ht]; exact hjT, ht⟩⟩
    have hfilcard : (Finset.univ.filter (fun t : Fin K.card => k t ∈ T)).card =
        (T ∩ K).card := by
      rw [← himg]
      exact (Finset.card_image_of_injective _ hk_inj).symm
    rw [hfilcard, hTK]


/-- **The intrinsic facet presentation of a face.**  A face `Q` of dimension `m` of a
simple bounded polyhedron is, in its affine hull, the polyhedron cut by the rows outside
its tight set that meet it: a simple bounded facet presentation in `ℝ^m` with
`K.card` rows, related to `Q` by an injective affine map. -/
theorem exists_intrinsic_presentation {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m)
    (hm : 1 ≤ m) :
    ∃ (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
      (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      IsFacetPresentation c e ∧ IsSimple c e ∧
      Bornology.IsBounded (Hirsch.Hpoly c e) ∧
      Function.Injective f ∧
      f '' (Hirsch.Hpoly c e) = Q := by
  classical
  obtain ⟨k, f, c, e, hk_inj, hk_mem, hk_surj, hfinj, hfrange, hfxid, he, hHpoly⟩ :=
    exists_row_transport a b hS hB hQ I hI K hKfacet hdim
  refine ⟨c, e, f, ?_, ?_, ?_, hfinj, ?_⟩
  · exact isFacetPresentation_transport a b hS hB hQ I hI K hKfacet k f c e
      hk_inj hk_mem hfrange hfxid he hdim hm
  · exact isSimple_transport a b hS hB hQ I hI K hKfacet k hk_inj hk_mem hk_surj f c e
      hfinj hfrange hfxid he hHpoly hdim
  · obtain ⟨hQne, J, hQJ⟩ := hQ
    have hmapP : ∀ y ∈ Hirsch.Hpoly c e, f y ∈ Hirsch.Hpoly a b := by
      intro y hy
      rw [hHpoly] at hy
      have hz : f y ∈ faceOf a b J := by
        rw [← hQJ]
        exact hy
      exact hz.1
    exact isBounded_of_injective_affine f hfinj hB hmapP
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hHpoly] at hy
      exact hy
    · intro hx
      have hxr : x ∈ Set.range f := by
        rw [hfrange]
        exact subset_affineSpan ℝ Q hx
      obtain ⟨y, rfl⟩ := hxr
      refine ⟨y, ?_, rfl⟩
      rw [hHpoly]
      exact hx



/-- An injective affine map preserves the dimension of the affine hull. -/
lemma finrank_direction_image {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f) (S : Set (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℝ (affineSpan ℝ (f '' S)).direction =
      Module.finrank ℝ (affineSpan ℝ S).direction := by
  have hTinj : Function.Injective f.linear := by
    have haff : ∀ z : EuclideanSpace ℝ (Fin m), f z = f 0 + f.linear z := by
      intro z
      have h := AffineMap.map_vadd f 0 z
      simpa [add_comm] using h
    intro x y hxy
    apply hfinj
    rw [haff x, haff y, hxy]
  rw [← AffineSubspace.map_span f S, AffineSubspace.map_direction]
  let g : (affineSpan ℝ S).direction →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    f.linear.comp (Submodule.subtype _)
  have hg : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hTinj hxy)
  have hrange : g.range = Submodule.map f.linear (affineSpan ℝ S).direction := by
    ext x
    simp [g, Submodule.mem_map]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hg

/-- An injective affine map sends open segments onto open segments. -/
lemma openSegment_image_affine {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f) (x y : EuclideanSpace ℝ (Fin m)) :
    f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) := by
  have haff : ∀ z : EuclideanSpace ℝ (Fin m), f z = f 0 + f.linear z := by
    intro z
    have h := AffineMap.map_vadd f 0 z
    simpa [add_comm] using h
  have hTinj : Function.Injective f.linear := by
    intro a b hab
    apply hfinj
    rw [haff a, haff b, hab]
  have hlin : ∀ (s t : ℝ), s + t = 1 → ∀ y1 y2 : EuclideanSpace ℝ (Fin m),
      f (s • y1 + t • y2) = s • f y1 + t • f y2 := by
    intro s t hst y1 y2
    rw [haff (s • y1 + t • y2), haff y1, haff y2, map_add, map_smul, map_smul,
      smul_add, smul_add]
    have hsum : s • f 0 + t • f 0 = f 0 := by rw [← add_smul, hst, one_smul]
    have h1 : (s • f 0 + s • f.linear y1) + (t • f 0 + t • f.linear y2)
        = (s • f 0 + t • f 0) + (s • f.linear y1 + t • f.linear y2) := by abel
    rw [h1, hsum]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, t, hs, ht, hst, hwt⟩ := hw
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [← hwt, hlin s t hst x y]
  · rintro ⟨s, t, hs, ht, hst, hzt⟩
    refine ⟨s • x + t • y, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    rw [hlin s t hst x y]
    exact hzt

/-- An injective affine map sends segments onto segments. -/
lemma segment_image_affine {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f) (x y : EuclideanSpace ℝ (Fin m)) :
    f '' segment ℝ x y = segment ℝ (f x) (f y) := by
  rw [← insert_endpoints_openSegment (𝕜 := ℝ) x y,
    ← insert_endpoints_openSegment (𝕜 := ℝ) (f x) (f y),
    Set.image_insert_eq, Set.image_insert_eq, openSegment_image_affine f hfinj x y]

/-- `IsExtreme` for segments transfers across an injective affine bijection onto `Q`. -/
lemma isExtreme_segment_image_iff {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    {P : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (himg : f '' P = Q) (u v : EuclideanSpace ℝ (Fin m)) :
    IsExtreme ℝ P (segment ℝ u v) ↔ IsExtreme ℝ Q (segment ℝ (f u) (f v)) := by
  have hmemQ : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ Q ↔ ∃ x' ∈ P, f x' = x := by
    intro x
    rw [← himg, Set.mem_image]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← segment_image_affine f hfinj u v]
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [← himg]
      exact ⟨w, h.subset hw, rfl⟩
    · intro x hx y hy z hz hzseg
      rw [← segment_image_affine f hfinj u v] at hz
      rw [Set.mem_image] at hz
      obtain ⟨z', hz'B, rfl⟩ := hz
      obtain ⟨x', hx'P, rfl⟩ := (hmemQ x).mp hx
      obtain ⟨y', hy'P, rfl⟩ := (hmemQ y).mp hy
      have hz'seg : z' ∈ openSegment ℝ x' y' := by
        have h := hzseg
        rw [← openSegment_image_affine f hfinj x' y'] at h
        rw [Set.mem_image] at h
        obtain ⟨w, hw, hweq⟩ := h
        exact hfinj hweq ▸ hw
      have : x' ∈ segment ℝ u v := h.left_mem_of_mem_openSegment hx'P hy'P hz'B hz'seg
      rw [← segment_image_affine f hfinj u v]
      exact ⟨x', this, rfl⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro z hz
      have hfzseg : f z ∈ segment ℝ (f u) (f v) := by
        rw [← segment_image_affine f hfinj u v]
        exact ⟨z, hz, rfl⟩
      have hfzQ : f z ∈ Q := h.subset hfzseg
      obtain ⟨z', hz'P, hz'eq⟩ := (hmemQ (f z)).mp hfzQ
      exact hfinj hz'eq ▸ hz'P
    · intro x hx y hy z hzB hzseg
      have hfx : f x ∈ Q := (hmemQ _).mpr ⟨x, hx, rfl⟩
      have hfy : f y ∈ Q := (hmemQ _).mpr ⟨y, hy, rfl⟩
      have hfz : f z ∈ segment ℝ (f u) (f v) := by
        rw [← segment_image_affine f hfinj u v]
        exact ⟨z, hzB, rfl⟩
      have hmem : f z ∈ openSegment ℝ (f x) (f y) := by
        rw [← openSegment_image_affine f hfinj x y]
        exact ⟨z, hzseg, rfl⟩
      have := h.left_mem_of_mem_openSegment hfx hfy hfz hmem
      rw [← segment_image_affine f hfinj u v] at this
      rw [Set.mem_image] at this
      obtain ⟨x', hx'B, hx'eq⟩ := this
      exact hfinj hx'eq ▸ hx'B


/-- Adjacency in the vertex-edge graph transfers across an injective affine bijection. -/
lemma adj_image_iff {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    {P : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (himg : f '' P = Q) (u v : EuclideanSpace ℝ (Fin m)) :
    Hirsch.Adj P u v ↔ Hirsch.Adj Q (f u) (f v) := by
  unfold Hirsch.Adj
  rw [isExtreme_segment_image_iff f hfinj himg u v]
  constructor
  · rintro ⟨hne, hext⟩
    exact ⟨fun h => hne (hfinj h), hext⟩
  · rintro ⟨hne, hext⟩
    exact ⟨fun h => hne (by rw [h]), hext⟩

/-- Walk reachability transfers across an injective affine bijection. -/
lemma reach_image_iff {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    {P : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (himg : f '' P = Q) (L : ℕ) {u v : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P) :
    Hirsch.Reach P L u v ↔ Hirsch.Reach Q L (f u) (f v) := by
  classical
  have hmemQ : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ Q ↔ ∃ x' ∈ P, f x' = x := by
    intro x
    rw [← himg, Set.mem_image]
  constructor
  · rintro ⟨w, h0, hL, hstep⟩
    refine ⟨fun i => f (w i), ?_, ?_, ?_⟩
    · show f (w 0) = f u
      rw [h0]
    · show f (w L) = f v
      rw [hL]
    · intro i hi
      rcases hstep i hi with heq | hadj
      · exact Or.inl (by show f (w i) = f (w (i + 1)); rw [heq])
      · exact Or.inr ((adj_image_iff f hfinj himg (w i) (w (i + 1))).mp hadj)
  · rintro ⟨W, h0, hL, hstep⟩
    -- all points of the walk lie in Q
    have hWQ : ∀ i, i ≤ L → W i ∈ Q := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [h0]
        exact (hmemQ _).mpr ⟨u, hu, rfl⟩
      | succ i ih =>
        intro hle
        have hlt : i < L := Nat.lt_of_succ_le hle
        rcases hstep i hlt with heq | hadj
        · have hiQ : W i ∈ Q := ih (le_of_lt hlt)
          rwa [← heq]
        · exact (hadj.2).subset (right_mem_segment ℝ _ _)
    -- pick preimages where they exist
    let w : ℕ → EuclideanSpace ℝ (Fin m) :=
      fun i => if h : ∃ x' ∈ P, f x' = W i then Classical.choose h else 0
    have hwW : ∀ i, (∃ x' ∈ P, f x' = W i) → f (w i) = W i := by
      intro i h
      simp only [w, dif_pos h]
      exact (Classical.choose_spec h).2
    have hex : ∀ i, i ≤ L → ∃ x' ∈ P, f x' = W i :=
      fun i hi => (hmemQ (W i)).mp (hWQ i hi)
    refine ⟨w, ?_, ?_, ?_⟩
    · apply hfinj
      rw [hwW 0 (hex 0 (Nat.zero_le L)), h0]
    · apply hfinj
      rw [hwW L (hex L le_rfl), hL]
    · intro i hi
      have hlt : i < L := hi
      have hexi : ∃ x' ∈ P, f x' = W i := hex i (le_of_lt hlt)
      have hexi1 : ∃ x' ∈ P, f x' = W (i + 1) := hex (i + 1) (Nat.succ_le_of_lt hlt)
      rcases hstep i hi with heq | hadj
      · left
        apply hfinj
        calc f (w i) = W i := hwW i hexi
          _ = W (i + 1) := heq
          _ = f (w (i + 1)) := (hwW (i + 1) hexi1).symm
      · right
        apply (adj_image_iff f hfinj himg (w i) (w (i + 1))).mpr
        have h1 : f (w i) = W i := hwW i hexi
        have h2 : f (w (i + 1)) = W (i + 1) := hwW (i + 1) hexi1
        rw [h1, h2]
        exact hadj


/-- An affine map sends bounded sets to bounded sets. -/
lemma isBounded_image_affine {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (f '' S) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hS
  have haff : ∀ z : EuclideanSpace ℝ (Fin m), f z = f 0 + f.linear z := by
    intro z
    have h := AffineMap.map_vadd f 0 z
    simpa [add_comm] using h
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap f.linear
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mpr
    ⟨‖f 0‖ + ‖T‖ * R, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hyR : ‖y‖ ≤ R := by
    have := hR hy
    simpa using this
  have hTy : ‖T y‖ ≤ ‖T‖ * ‖y‖ := ContinuousLinearMap.le_opNorm T y
  have hTnn : (0 : ℝ) ≤ ‖T‖ := norm_nonneg T
  calc ‖f y‖ = ‖f 0 + f.linear y‖ := by rw [haff y]
    _ ≤ ‖f 0‖ + ‖f.linear y‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + ‖T‖ * ‖y‖ := by
        have h1 : ‖f.linear y‖ = ‖T y‖ := rfl
        linarith [hTy]
    _ ≤ ‖f 0‖ + ‖T‖ * R := by nlinarith


/-! ### Faces and facets under the intrinsic transport -/

lemma row_le_iff {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {K : Finset (Fin n)} {k : Fin K.card → Fin n}
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (t : Fin K.card) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪ c t, y⟫ ≤ e t ↔ ⟪ a (k t), f y⟫ ≤ b (k t) := by
  rw [he t, hfxid t y]
  constructor <;> intro h <;> linarith

lemma row_eq_iff {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {K : Finset (Fin n)} {k : Fin K.card → Fin n}
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (t : Fin K.card) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪ c t, y⟫ = e t ↔ ⟪ a (k t), f y⟫ = b (k t) := by
  rw [he t, hfxid t y]
  constructor <;> intro h <;> linarith

lemma Hpoly_mem_iff {d n m : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin n → EuclideanSpace ℝ (Fin m)) (e : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q) (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ Hirsch.Hpoly c e ↔ f y ∈ Q := by
  rw [hHpoly]
  rfl

lemma image_preimage_eq {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hsurj : ∀ z ∈ Q, ∃ y, f y = z) :
    f '' (f ⁻¹' Q) = Q := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    obtain ⟨y, rfl⟩ := hsurj z hz
    exact ⟨y, hz, rfl⟩

/-- Under the transport, the faces of the intrinsic presentation are the faces of the
ambient polyhedron cut by `I` together with transported extra rows. -/
lemma image_faceOf_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (K : Finset (Fin n)) (c : Fin K.card → EuclideanSpace ℝ (Fin m))
    (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin K.card → Fin n)
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (hsurj : ∀ z ∈ Q, ∃ y, f y = z)
    (J : Finset (Fin K.card)) :
    f '' faceOf c e J = faceOf a b (I ∪ J.image k) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyP, hyJ⟩ := hy
    have hfyQ : f y ∈ Q := (Hpoly_mem_iff c e f hHpoly y).mp hyP
    refine ⟨?_, ?_⟩
    · rw [hQI] at hfyQ
      exact hfyQ.1
    · intro i hi
      rw [Finset.mem_union] at hi
      rcases hi with hi | hi
      · rw [hQI] at hfyQ
        exact hfyQ.2 i hi
      · rw [Finset.mem_image] at hi
        obtain ⟨t, ht, rfl⟩ := hi
        exact (row_eq_iff a b c e f hfxid he t y).mp (hyJ t ht)
  · intro hz
    have hzQ : z ∈ Q := by
      rw [hQI]
      exact ⟨hz.1, fun i hi => hz.2 i (Finset.mem_union_left _ hi)⟩
    obtain ⟨y, rfl⟩ := hsurj z hzQ
    refine ⟨y, ?_, rfl⟩
    refine ⟨(Hpoly_mem_iff c e f hHpoly y).mpr hzQ, fun t ht => ?_⟩
    have hmem : k t ∈ I ∪ J.image k :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem k ht)
    exact (row_eq_iff a b c e f hfxid he t y).mpr (hz.2 (k t) hmem)


/-- `dim` is preserved by an injective affine map. -/
lemma dim_image_eq {m d : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f) (S : Set (EuclideanSpace ℝ (Fin m))) :
    dim (f '' S) = dim S :=
  finrank_direction_image f hfinj S

/-- Images of faces of the intrinsic presentation are faces of the ambient polyhedron. -/
lemma isFace_image_of_isFace {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (K : Finset (Fin n)) (c : Fin K.card → EuclideanSpace ℝ (Fin m))
    (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin K.card → Fin n)
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (hsurj : ∀ z ∈ Q, ∃ y, f y = z)
    {K' : Set (EuclideanSpace ℝ (Fin m))} (hK' : IsFace c e K') :
    IsFace a b (f '' K') := by
  obtain ⟨hne, J, hK'J⟩ := hK'
  refine ⟨?_, I ∪ J.image k, ?_⟩
  · exact hne.image f
  · rw [hK'J]
    exact image_faceOf_transport a b I hQI K c e f k hfxid he hHpoly hsurj J

/-- The intrinsic polyhedron has the dimension of the face. -/
lemma dim_Hpoly_eq {d n m : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin m)) (e : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (hsurj : ∀ z ∈ Q, ∃ y, f y = z) :
    dim (Hirsch.Hpoly c e) = dim Q := by
  rw [← image_preimage_eq f hsurj, ← hHpoly]
  exact (dim_image_eq f hfinj (Hirsch.Hpoly c e)).symm

/-- Preimages of faces of `Q` (contained in `Q`) are faces of the intrinsic
presentation. -/
lemma isFace_preimage_of_isFace {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (Kset : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ Kset ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin Kset.card → Fin n) (hk_mem : ∀ t, k t ∈ Kset)
    (hk_surj : ∀ j ∈ Kset, ∃ t, k t = j)
    (c : Fin Kset.card → EuclideanSpace ℝ (Fin m)) (e : Fin Kset.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hface : IsFace a b K) (hKQ : K ⊆ Q) :
    IsFace c e (f ⁻¹' K) := by
  classical
  obtain ⟨hKne, J', hKJ'⟩ := hface
  have hKJ'I : K = faceOf a b (J' ∪ I) := by
    ext z
    constructor
    · intro hz
      have hz' : z ∈ faceOf a b J' := by rwa [hKJ'] at hz
      have hzQ : z ∈ Q := hKQ hz
      rw [hQI] at hzQ
      exact ⟨hz'.1, fun i hi => by
        rw [Finset.mem_union] at hi
        rcases hi with hi | hi
        · exact hz'.2 i hi
        · exact hzQ.2 i hi⟩
    · intro hz
      rw [hKJ']
      exact ⟨hz.1, fun i hi => hz.2 i (Finset.mem_union_left _ hi)⟩
  let T : Finset (Fin Kset.card) := Finset.univ.filter (fun t => k t ∈ J' ∪ I)
  have hTimg : T.image k = (J' ∪ I) ∩ Kset := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_image] at hj
      obtain ⟨t, ht, rfl⟩ := hj
      rw [Finset.mem_inter]
      refine ⟨?_, hk_mem t⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ht
    · intro hj
      rw [Finset.mem_inter] at hj
      obtain ⟨hj, hjK⟩ := hj
      obtain ⟨t, ht⟩ := hk_surj j hjK
      rw [Finset.mem_image]
      exact ⟨t, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ht]
        exact hj, ht⟩
  have hJI : J' ∪ I = I ∪ T.image k := by
    rw [hTimg]
    ext j
    constructor
    · intro hj
      rw [Finset.mem_union] at hj
      by_cases hjI : j ∈ I
      · exact Finset.mem_union_left _ hjI
      · apply Finset.mem_union_right
        rw [Finset.mem_inter]
        constructor
        · rcases hj with hjJ' | hjI'
          · exact Finset.mem_union_left _ hjJ'
          · exact absurd hjI' hjI
        · rcases hj with hjJ' | hjI'
          · have hnon : (faceOf a b (insert j I)).Nonempty := by
              obtain ⟨z, hz⟩ := hKne
              rw [hKJ'I] at hz
              exact ⟨z, hz.1, fun i hi => by
                rw [Finset.mem_insert] at hi
                rcases hi with hji | hi
                · rw [hji]; exact hz.2 j (Finset.mem_union_left _ hjJ')
                · exact hz.2 i (Finset.mem_union_right _ hi)⟩
            exact (hKfacet j).mpr ⟨hjI, hnon⟩
          · exact absurd hjI' hjI
    · intro hj
      rw [Finset.mem_union] at hj
      rcases hj with hjI | hj
      · exact Finset.mem_union_right _ hjI
      · exact (Finset.mem_inter.mp hj).1
  refine ⟨?_, T, ?_⟩
  · obtain ⟨z, hz⟩ := hKne
    have hzQ : z ∈ Q := hKQ hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hzQ
    obtain ⟨y, rfl⟩ := hzr
    exact ⟨y, by rw [Set.mem_preimage]; exact hz⟩
  · ext y
    rw [Set.mem_preimage]
    rw [hKJ'I, hJI]
    constructor
    · intro hy
      have hfyP : f y ∈ Hirsch.Hpoly a b := hy.1
      have hfyQ : f y ∈ Q := by
        rw [hQI]
        exact ⟨hfyP, fun i hi => hy.2 i (Finset.mem_union_left _ hi)⟩
      refine ⟨(Hpoly_mem_iff c e f hHpoly y).mpr hfyQ, fun t ht => ?_⟩
      have hkt : k t ∈ I ∪ T.image k :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem k ht)
      exact (row_eq_iff a b c e f hfxid he t y).mpr (hy.2 (k t) hkt)
    · intro hy
      have hyP : y ∈ Hirsch.Hpoly c e := hy.1
      have hyT : ∀ t ∈ T, ⟪ c t, y⟫ = e t := hy.2
      have hfyQ : f y ∈ Q := (Hpoly_mem_iff c e f hHpoly y).mp hyP
      rw [hQI] at hfyQ
      refine ⟨hfyQ.1, fun i hi => ?_⟩
      rw [Finset.mem_union] at hi
      rcases hi with hi | hi
      · exact hfyQ.2 i hi
      · rw [Finset.mem_image] at hi
        obtain ⟨t, ht, rfl⟩ := hi
        exact (row_eq_iff a b c e f hfxid he t y).mp (hyT t ht)


/-- Facets of the intrinsic presentation correspond to the facets of `Q` through `f`. -/
lemma facetsOfFace_image_iff {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (K' : Set (EuclideanSpace ℝ (Fin m))) :
    K' ∈ facetsOfFace c e (Hirsch.Hpoly c e) ↔ f '' K' ∈ facetsOfFace a b Q := by
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  constructor
  · intro h
    obtain ⟨hface, hsub, hdim⟩ := h
    refine ⟨isFace_image_of_isFace a b I hQI K c e f k hfxid he hHpoly hsurj hface, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact (Hpoly_mem_iff c e f hHpoly y).mp (hsub hy)
    · rw [dim_image_eq f hfinj K']
      exact hdim.trans (dim_Hpoly_eq c e f hfinj hHpoly hsurj)
  · intro h
    obtain ⟨hface, hsub, hdim⟩ := h
    have hKsub : K' ⊆ Hirsch.Hpoly c e := by
      intro y hy
      rw [Hpoly_mem_iff c e f hHpoly y]
      exact hsub ⟨y, hy, rfl⟩
    have hpre : f ⁻¹' (f '' K') = K' := by
      ext y
      constructor
      · rintro ⟨y', hy', hfy⟩
        exact hfinj hfy ▸ hy'
      · intro hy
        exact ⟨y, hy, rfl⟩
    have hface' : IsFace c e K' := by
      have h1 := isFace_preimage_of_isFace a b I hQI K hKfacet k hk_mem hk_surj
        c e f hfxid he hHpoly hfrange hface hsub
      rwa [hpre] at h1
    have hdim' : dim K' + 1 = dim (Hirsch.Hpoly c e) := by
      have h1 : dim (f '' K') = dim K' := dim_image_eq f hfinj K'
      have h2 : dim (Hirsch.Hpoly c e) = dim Q := dim_Hpoly_eq c e f hfinj hHpoly hsurj
      omega
    exact ⟨hface', hKsub, hdim'⟩

/-- The facet sets have the same encardinality. -/
lemma encard_facets_eq {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q) :
    (facetsOfFace c e (Hirsch.Hpoly c e)).encard = (facetsOfFace a b Q).encard := by
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  have hiff : ∀ K' : Set (EuclideanSpace ℝ (Fin m)),
      K' ∈ facetsOfFace c e (Hirsch.Hpoly c e) ↔ f '' K' ∈ facetsOfFace a b Q :=
    fun K' => facetsOfFace_image_iff a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly K'
  have hinj : Set.InjOn (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K')
      (facetsOfFace c e (Hirsch.Hpoly c e)) := by
    intro K1 h1 K2 h2 heq
    change f '' K1 = f '' K2 at heq
    have h1sub : K1 ⊆ Hirsch.Hpoly c e := h1.2.1
    have h2sub : K2 ⊆ Hirsch.Hpoly c e := h2.2.1
    ext y
    constructor
    · intro hy
      have : f y ∈ f '' K2 := by
        rw [← heq]
        exact ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hfz⟩ := this
      have hzy : z = y := hfinj hfz
      exact hzy ▸ hz
    · intro hy
      have : f y ∈ f '' K1 := by
        rw [heq]
        exact ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hfz⟩ := this
      have hzy : z = y := hfinj hfz
      exact hzy ▸ hz
  have himage : (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') ''
      facetsOfFace c e (Hirsch.Hpoly c e) = facetsOfFace a b Q := by
    ext K
    constructor
    · rintro ⟨K', hK', rfl⟩
      exact (hiff K').mp hK'
    · intro hK
      have hKsub : K ⊆ Q := hK.2.1
      have hpre : f '' (f ⁻¹' K) = K := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hz
          obtain ⟨y, rfl⟩ := hsurj z (hKsub hz)
          exact ⟨y, hz, rfl⟩
      refine ⟨f ⁻¹' K, ?_, hpre⟩
      exact (hiff (f ⁻¹' K)).mpr (by rw [hpre]; exact hK)
  rw [← himage]
  exact (Set.InjOn.encard_image hinj).symm


/-- Vertices surrounded by a transported family of facets correspond under `f`. -/
lemma surroundedBy_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (𝔛' : Set (Set (EuclideanSpace ℝ (Fin m))))
    (hXf : 𝔛' ⊆ facetsOfFace c e (Hirsch.Hpoly c e))
    (y : EuclideanSpace ℝ (Fin m)) :
    f y ∈ surroundedBy a b Q ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛')
      ↔ y ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔛' := by
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  have hbdd : ∀ K' : Set (EuclideanSpace ℝ (Fin m)),
      K' ∈ facetsOfFace c e (Hirsch.Hpoly c e) ↔ f '' K' ∈ facetsOfFace a b Q :=
    fun K' => facetsOfFace_image_iff a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly K'
  have hmap : ∀ y, f y ∈ Q ↔ y ∈ Hirsch.Hpoly c e := fun y => (Hpoly_mem_iff c e f hHpoly y).symm
  unfold surroundedBy
  constructor
  · rintro ⟨hext, hfac⟩
    refine ⟨(extremePoints_map_iff f hfinj hmap hsurj y).mpr hext, ?_⟩
    intro K' hK' hyK'
    have hmem : f '' K' ∈ facetsOfFace a b Q := (hbdd K').mp hK'
    have hvK : f y ∈ f '' K' := ⟨y, hyK', rfl⟩
    obtain ⟨K'', hK'', heq⟩ := hfac (f '' K') hmem hvK
    simp only [] at heq
    have hK''fac : K'' ∈ facetsOfFace c e (Hirsch.Hpoly c e) := hXf hK''
    have heq' : K'' = K' := by
      ext z
      constructor
      · intro hz
        have : f z ∈ f '' K' := by
          rw [← heq]
          exact ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hfw⟩ := this
        have hwz : w = z := hfinj hfw
        exact hwz ▸ hw
      · intro hz
        have : f z ∈ f '' K'' := by
          rw [heq]
          exact ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hfw⟩ := this
        have hwz : w = z := hfinj hfw
        exact hwz ▸ hw
    exact heq' ▸ hK''
  · rintro ⟨hext, hfac⟩
    refine ⟨(extremePoints_map_iff f hfinj hmap hsurj y).mp hext, ?_⟩
    intro Kmem hKmem hmemK
    have hKsub : Kmem ⊆ Q := hKmem.2.1
    let K' : Set (EuclideanSpace ℝ (Fin m)) := f ⁻¹' Kmem
    have hpre : f '' K' = Kmem := by
      ext z
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact hy'
      · intro hz
        obtain ⟨z', rfl⟩ := hsurj z (hKsub hz)
        exact ⟨z', hz, rfl⟩
    have hK'fac : K' ∈ facetsOfFace c e (Hirsch.Hpoly c e) :=
      (hbdd K').mpr (by rw [hpre]; exact hKmem)
    have hyK' : y ∈ K' := by
      have : f y ∈ f '' K' := by
        rw [hpre]
        exact hmemK
      obtain ⟨w, hw, hfw⟩ := this
      have hwy : w = y := hfinj hfw
      exact hwy ▸ hw
    exact ⟨K', hfac K' hK'fac hyK', hpre⟩


/-- The Property-A clique clause transports from Q to the intrinsic presentation. -/
lemma clique_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (I : Finset (Fin n)) (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (𝔛 𝔜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hXU : 𝔛 ∪ 𝔜 = facetsOfFace a b Q) (hDis : Disjoint 𝔛 𝔜)
    (hXc : 𝔛.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞))
    (hYc : 𝔜.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞))
    (hXne : (surroundedBy a b Q 𝔛).Nonempty)
    (hYne : (surroundedBy a b Q 𝔜).Nonempty)
    (hwit : ∀ 𝔛' 𝔜' : Set (Set (EuclideanSpace ℝ (Fin m))),
      𝔛' ∪ 𝔜' = facetsOfFace c e (Hirsch.Hpoly c e) → Disjoint 𝔛' 𝔜' →
      𝔛'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞) →
      𝔜'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞) →
      (surroundedBy c e (Hirsch.Hpoly c e) 𝔛').Nonempty →
      (surroundedBy c e (Hirsch.Hpoly c e) 𝔜').Nonempty →
      ∃ u ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔛',
        ∃ v ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔜',
          Hirsch.Reach (Hirsch.Hpoly c e) (dim (Hirsch.Hpoly c e)) u v) :
    ∃ u ∈ surroundedBy a b Q 𝔛, ∃ v ∈ surroundedBy a b Q 𝔜,
      Hirsch.Reach Q (dim Q) u v := by
  classical
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  set F : Set (Set (EuclideanSpace ℝ (Fin m))) := facetsOfFace c e (Hirsch.Hpoly c e) with hF
  set G : Set (Set (EuclideanSpace ℝ (Fin d))) := facetsOfFace a b Q with hG
  have hiff : ∀ K' : Set (EuclideanSpace ℝ (Fin m)), K' ∈ F ↔ f '' K' ∈ G :=
    fun K' => facetsOfFace_image_iff a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly K'
  have hdim : dim (Hirsch.Hpoly c e) = dim Q :=
    dim_Hpoly_eq c e f hfinj hHpoly hsurj
  have hpreK : ∀ Km ∈ G, f '' (f ⁻¹' Km) = Km := by
    intro Km hKm
    have hKmQ : Km ⊆ Q := hKm.2.1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, rfl⟩ := hsurj z (hKmQ hz)
      exact ⟨y, hz, rfl⟩
  have hpre_fac : ∀ Km ∈ G, f ⁻¹' Km ∈ F := by
    intro Km hKm
    exact (hiff (f ⁻¹' Km)).mpr (by rw [hpreK Km hKm]; exact hKm)
  have hPhi_inj : ∀ K1 ∈ F, ∀ K2 ∈ F, f '' K1 = f '' K2 → K1 = K2 := by
    intro K1 h1 K2 h2 heq
    change f '' K1 = f '' K2 at heq
    ext z
    constructor
    · intro hz
      have : f z ∈ f '' K2 := by
        rw [← heq]
        exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hfw⟩ := this
      have hwz : w = z := hfinj hfw
      exact hwz ▸ hw
    · intro hz
      have : f z ∈ f '' K1 := by
        rw [heq]
        exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hfw⟩ := this
      have hwz : w = z := hfinj hfw
      exact hwz ▸ hw
  have hG_of : 𝔛 ⊆ G := by
    intro Km hKm
    rw [← hXU]
    exact Or.inl hKm
  have hY_of : 𝔜 ⊆ G := by
    intro Km hKm
    rw [← hXU]
    exact Or.inr hKm
  let 𝔛' : Set (Set (EuclideanSpace ℝ (Fin m))) := {K' ∈ F | f '' K' ∈ 𝔛}
  let 𝔜' : Set (Set (EuclideanSpace ℝ (Fin m))) := {K' ∈ F | f '' K' ∈ 𝔜}
  have hX'F : 𝔛' ⊆ F := fun _ h => h.1
  have hY'F : 𝔜' ⊆ F := fun _ h => h.1
  have hX'U : 𝔛' ∪ 𝔜' = F := by
    ext K'
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hK'
      have hmem : f '' K' ∈ G := (hiff K').mp hK'
      have hmemU : f '' K' ∈ 𝔛 ∪ 𝔜 := by rw [hXU]; exact hmem
      rcases hmemU with hKX | hKY
      · exact Or.inl ⟨hK', hKX⟩
      · exact Or.inr ⟨hK', hKY⟩
  have hX'Dis : Disjoint 𝔛' 𝔜' := by
    rw [Set.disjoint_left]
    intro K' hX hY
    have hmem : f '' K' ∈ 𝔛 ∩ 𝔜 := ⟨hX.2, hY.2⟩
    rw [Set.disjoint_left] at hDis
    exact hDis hX.2 hY.2
  have hPhiX' : (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛' = 𝔛 := by
    ext Km
    constructor
    · rintro ⟨K', hK', rfl⟩
      exact hK'.2
    · intro hKm
      have hKmG : Km ∈ G := hG_of hKm
      refine ⟨f ⁻¹' Km, ⟨hpre_fac Km hKmG, ?_⟩, hpreK Km hKmG⟩
      rw [hpreK Km hKmG]
      exact hKm
  have hPhiY' : (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔜' = 𝔜 := by
    ext Km
    constructor
    · rintro ⟨K', hK', rfl⟩
      exact hK'.2
    · intro hKm
      have hKmG : Km ∈ G := hY_of hKm
      refine ⟨f ⁻¹' Km, ⟨hpre_fac Km hKmG, ?_⟩, hpreK Km hKmG⟩
      rw [hpreK Km hKmG]
      exact hKm
  have hencX : 𝔛'.encard = 𝔛.encard := by
    have hinjX : Set.InjOn (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') 𝔛' :=
      fun K1 h1 K2 h2 heq => hPhi_inj K1 h1.1 K2 h2.1 heq
    rw [← hPhiX']
    exact (Set.InjOn.encard_image hinjX).symm
  have hencY : 𝔜'.encard = 𝔜.encard := by
    have hinjY : Set.InjOn (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') 𝔜' :=
      fun K1 h1 K2 h2 heq => hPhi_inj K1 h1.1 K2 h2.1 heq
    rw [← hPhiY']
    exact (Set.InjOn.encard_image hinjY).symm
  have hX'c : 𝔛'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞) := by
    rw [hencX, hdim]
    exact hXc
  have hY'c : 𝔜'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞) := by
    rw [hencY, hdim]
    exact hYc
  have hX'ne : (surroundedBy c e (Hirsch.Hpoly c e) 𝔛').Nonempty := by
    obtain ⟨v, hv⟩ := hXne
    have hvQ : v ∈ Q := hv.1.1
    obtain ⟨y, rfl⟩ := hsurj v hvQ
    refine ⟨y, ?_⟩
    have hv' : f y ∈ surroundedBy a b Q ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛') := by
      rw [hPhiX']
      exact hv
    exact (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
      hfxid he hHpoly 𝔛' hX'F y).mp hv'
  have hY'ne : (surroundedBy c e (Hirsch.Hpoly c e) 𝔜').Nonempty := by
    obtain ⟨v, hv⟩ := hYne
    have hvQ : v ∈ Q := hv.1.1
    obtain ⟨y, rfl⟩ := hsurj v hvQ
    refine ⟨y, ?_⟩
    have hv' : f y ∈ surroundedBy a b Q ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔜') := by
      rw [hPhiY']
      exact hv
    exact (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
      hfxid he hHpoly 𝔜' hY'F y).mp hv'
  obtain ⟨u', hu', v', hv', hreach'⟩ := hwit 𝔛' 𝔜' hX'U hX'Dis hX'c hY'c hX'ne hY'ne
  have hu'H : u' ∈ Hirsch.Hpoly c e := hu'.1.1
  have himgQ : f '' Hirsch.Hpoly c e = Q := by
    rw [hHpoly]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, rfl⟩ := hsurj z hz
      exact ⟨y, hz, rfl⟩
  refine ⟨f u', ?_, f v', ?_, ?_⟩
  · have h1 : f u' ∈ surroundedBy a b Q
        ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛') :=
      (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
        hfxid he hHpoly 𝔛' hX'F u').mpr hu'
    rwa [hPhiX'] at h1
  · have h1 : f v' ∈ surroundedBy a b Q
        ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔜') :=
      (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
        hfxid he hHpoly 𝔜' hY'F v').mpr hv'
    rwa [hPhiY'] at h1
  · rw [hdim] at hreach'
    exact (reach_image_iff f hfinj himgQ (dim Q) hu'H).mp hreach'


/-- The Property-A clique clause transports from the intrinsic presentation to `Q`. -/
lemma clique_transport' {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (I : Finset (Fin n)) (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q)
    (𝔛' 𝔜' : Set (Set (EuclideanSpace ℝ (Fin m))))
    (hXU : 𝔛' ∪ 𝔜' = facetsOfFace c e (Hirsch.Hpoly c e)) (hDis : Disjoint 𝔛' 𝔜')
    (hXc : 𝔛'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞))
    (hYc : 𝔜'.encard ≤ ((dim (Hirsch.Hpoly c e) + 1 : ℕ) : ℕ∞))
    (hXne : (surroundedBy c e (Hirsch.Hpoly c e) 𝔛').Nonempty)
    (hYne : (surroundedBy c e (Hirsch.Hpoly c e) 𝔜').Nonempty)
    (hwit : ∀ 𝔛 𝔜 : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝔛 ∪ 𝔜 = facetsOfFace a b Q → Disjoint 𝔛 𝔜 →
      𝔛.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞) →
      𝔜.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞) →
      (surroundedBy a b Q 𝔛).Nonempty →
      (surroundedBy a b Q 𝔜).Nonempty →
      ∃ u ∈ surroundedBy a b Q 𝔛, ∃ v ∈ surroundedBy a b Q 𝔜,
        Hirsch.Reach Q (dim Q) u v) :
    ∃ u ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔛',
      ∃ v ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔜',
        Hirsch.Reach (Hirsch.Hpoly c e) (dim (Hirsch.Hpoly c e)) u v := by
  classical
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  set F : Set (Set (EuclideanSpace ℝ (Fin m))) := facetsOfFace c e (Hirsch.Hpoly c e) with hF
  set G : Set (Set (EuclideanSpace ℝ (Fin d))) := facetsOfFace a b Q with hG
  have hiff : ∀ K' : Set (EuclideanSpace ℝ (Fin m)), K' ∈ F ↔ f '' K' ∈ G :=
    fun K' => facetsOfFace_image_iff a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly K'
  have hdim : dim (Hirsch.Hpoly c e) = dim Q :=
    dim_Hpoly_eq c e f hfinj hHpoly hsurj
  have hPhi_image : ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' F) = G := by
    ext Km
    constructor
    · rintro ⟨K', hK', rfl⟩
      exact (hiff K').mp hK'
    · intro hKm
      have hKmQ : Km ⊆ Q := hKm.2.1
      have hpre : f '' (f ⁻¹' Km) = Km := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hz
          obtain ⟨y, rfl⟩ := hsurj z (hKmQ hz)
          exact ⟨y, hz, rfl⟩
      exact ⟨f ⁻¹' Km, (hiff (f ⁻¹' Km)).mpr (by rw [hpre]; exact hKm), hpre⟩
  have hPhi_inj : ∀ K1 ∈ F, ∀ K2 ∈ F, f '' K1 = f '' K2 → K1 = K2 := by
    intro K1 h1 K2 h2 heq
    change f '' K1 = f '' K2 at heq
    ext z
    constructor
    · intro hz
      have : f z ∈ f '' K2 := by
        rw [← heq]
        exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hfw⟩ := this
      have hwz : w = z := hfinj hfw
      exact hwz ▸ hw
    · intro hz
      have : f z ∈ f '' K1 := by
        rw [heq]
        exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hfw⟩ := this
      have hwz : w = z := hfinj hfw
      exact hwz ▸ hw
  have hX'F : 𝔛' ⊆ F := by
    intro K' hK'
    rw [← hXU]
    exact Or.inl hK'
  have hY'F : 𝔜' ⊆ F := by
    intro K' hK'
    rw [← hXU]
    exact Or.inr hK'
  let 𝔛 : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛'
  let 𝔜 : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔜'
  have hXU' : 𝔛 ∪ 𝔜 = facetsOfFace a b Q := by
    change ((fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔛' ∪
      (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') '' 𝔜') = G
    rw [← Set.image_union, hXU]
    exact hPhi_image
  have hDis' : Disjoint 𝔛 𝔜 := by
    rw [Set.disjoint_left]
    rintro Km ⟨K1', hK1', rfl⟩ ⟨K2', hK2', h2⟩
    have hK21 : K2' = K1' := hPhi_inj K2' (hY'F hK2') K1' (hX'F hK1') h2
    have hmem : K1' ∈ 𝔛' ∩ 𝔜' := ⟨hK1', hK21 ▸ hK2'⟩
    rw [Set.disjoint_left] at hDis
    exact hDis hK1' (hK21 ▸ hK2')
  have hencX : 𝔛.encard = 𝔛'.encard := by
    have hinjX : Set.InjOn (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') 𝔛' :=
      fun K1 h1 K2 h2 heq => hPhi_inj K1 (hX'F h1) K2 (hX'F h2) heq
    exact Set.InjOn.encard_image hinjX
  have hencY : 𝔜.encard = 𝔜'.encard := by
    have hinjY : Set.InjOn (fun K' : Set (EuclideanSpace ℝ (Fin m)) => f '' K') 𝔜' :=
      fun K1 h1 K2 h2 heq => hPhi_inj K1 (hY'F h1) K2 (hY'F h2) heq
    exact Set.InjOn.encard_image hinjY
  have hXc' : 𝔛.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞) := by
    rw [hencX, ← hdim]
    exact hXc
  have hYc' : 𝔜.encard ≤ ((dim Q + 1 : ℕ) : ℕ∞) := by
    rw [hencY, ← hdim]
    exact hYc
  have hXne' : (surroundedBy a b Q 𝔛).Nonempty := by
    obtain ⟨v, hv⟩ := hXne
    have hvH : v ∈ Hirsch.Hpoly c e := hv.1.1
    exact ⟨f v, (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly 𝔛' hX'F v).mpr hv⟩
  have hYne' : (surroundedBy a b Q 𝔜).Nonempty := by
    obtain ⟨v, hv⟩ := hYne
    exact ⟨f v, (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly 𝔜' hY'F v).mpr hv⟩
  obtain ⟨u, hu, v, hv, hreach⟩ := hwit 𝔛 𝔜 hXU' hDis' hXc' hYc' hXne' hYne'
  have huQ : u ∈ Q := hu.1.1
  have hvQ : v ∈ Q := hv.1.1
  obtain ⟨u', rfl⟩ := hsurj u huQ
  obtain ⟨v', rfl⟩ := hsurj v hvQ
  have hmap : ∀ y, f y ∈ Q ↔ y ∈ Hirsch.Hpoly c e :=
    fun y => (Hpoly_mem_iff c e f hHpoly y).symm
  refine ⟨u', ?_, v', ?_, ?_⟩
  · exact (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly 𝔛' hX'F u').mp hu
  · exact (surroundedBy_transport a b I hQI K hKfacet k hk_mem hk_surj
      c e f hfinj hfrange hfxid he hHpoly 𝔜' hY'F v').mp hv
  · have himgQ : f '' Hirsch.Hpoly c e = Q := by
      rw [hHpoly]
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        obtain ⟨y, rfl⟩ := hsurj z hz
        exact ⟨y, hz, rfl⟩
    have hu'H : u' ∈ Hirsch.Hpoly c e := (surroundedBy_transport a b I hQI K hKfacet
      k hk_mem hk_surj c e f hfinj hfrange hfxid he hHpoly 𝔛' hX'F u').mp hu |>.1.1
    have hreach' : Hirsch.Reach (Hirsch.Hpoly c e) (dim Q) u' v' :=
      (reach_image_iff f hfinj himgQ (dim Q) hu'H).mpr hreach
    rwa [← hdim] at hreach'


/-- **Property A transports across the intrinsic presentation.** -/
lemma hasPropertyA_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (I : Finset (Fin n)) (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q) :
    HasPropertyA c e (Hirsch.Hpoly c e) ↔ HasPropertyA a b Q := by
  classical
  have hsurj : ∀ z ∈ Q, ∃ y, f y = z := by
    intro z hz
    have hzr : z ∈ Set.range f := by
      rw [hfrange]
      exact subset_affineSpan ℝ Q hz
    exact hzr
  have hdim : dim (Hirsch.Hpoly c e) = dim Q :=
    dim_Hpoly_eq c e f hfinj hHpoly hsurj
  have hencard : (facetsOfFace c e (Hirsch.Hpoly c e)).encard =
      (facetsOfFace a b Q).encard :=
    encard_facets_eq a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange hfxid he hHpoly
  have himgQ : f '' Hirsch.Hpoly c e = Q := by
    rw [hHpoly]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, rfl⟩ := hsurj z hz
      exact ⟨y, hz, rfl⟩
  constructor
  · intro h
    obtain ⟨hface, hbdd, hlow, hhigh, hcl⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hne, -, -⟩ := hface
      obtain ⟨y, hy⟩ := hne
      exact ⟨⟨f y, (Hpoly_mem_iff c e f hHpoly y).mp hy⟩, I, hQI⟩
    · rw [← himgQ]
      exact isBounded_image_affine f hbdd
    · rw [← hdim, ← hencard]
      exact hlow
    · rw [← hdim, ← hencard]
      exact hhigh
    · intro 𝔛 𝔜 hXU hDis hXc hYc hXne hYne
      exact clique_transport a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
        hfxid he hHpoly 𝔛 𝔜 hXU hDis hXc hYc hXne hYne hcl
  · intro h
    obtain ⟨hface, hbdd, hlow, hhigh, hcl⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hne, J, hQJ⟩ := hface
      refine ⟨?_, ∅, ?_⟩
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨y, rfl⟩ := hsurj z hz
        exact ⟨y, (Hpoly_mem_iff c e f hHpoly y).mpr hz⟩
      · ext y
        constructor
        · intro hy
          exact ⟨hy, fun i hi => absurd hi (by simp)⟩
        · intro hy
          exact hy.1
    · refine isBounded_of_injective_affine f hfinj hbdd ?_
      intro y hy
      exact (Hpoly_mem_iff c e f hHpoly y).mp hy
    · rw [hdim, hencard]
      exact hlow
    · rw [hdim, hencard]
      exact hhigh
    · intro 𝔛' 𝔜' hXU hDis hXc hYc hXne hYne
      exact clique_transport' a b I hQI K hKfacet k hk_mem hk_surj c e f hfinj hfrange
        hfxid he hHpoly 𝔛' 𝔜' hXU hDis hXc hYc hXne hYne hcl


end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Property A transports across the intrinsic presentation.** -/
theorem solution {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (I : Finset (Fin n)) (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪ a (k t), f x⟫ = ⟪ c t, x⟫ + ⟪ a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪ a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q) :
    HasPropertyA c e (Hirsch.Hpoly c e) ↔ HasPropertyA a b Q :=
  KleeWalkup67.FiveStep.hasPropertyA_transport a b I hQI K hKfacet k hk_mem hk_surj
    c e f hfinj hfrange hfxid he hHpoly
