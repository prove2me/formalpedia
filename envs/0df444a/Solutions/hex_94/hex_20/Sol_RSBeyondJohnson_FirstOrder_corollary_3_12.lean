-- Prove2me | solution 1 for RSBeyondJohnson.FirstOrder.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:56.796718+00:00
-- url     : https://prove2.me/submissions/62e9da43-26ff-44d1-b854-e536056d1b9e

import Mathlib

open Polynomial

namespace RSBeyondJohnson.FirstOrder

private theorem mem_filtered_iff {F : Type*} [Field F] {d : ℕ} {p : F[X]} :
    p ∈ degreeLT F (d + 1) ↔ p.natDegree ≤ d := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- Impose only the selected rows on the filtered space, as an `F`-linear map. -/
private theorem filtered_kernel {F I J : Type*} [Field F] [Fintype J] {N b d : ℕ}
    (A : Matrix I (Fin N) F[X]) (rowIndex : J → I)
    (hdeg : ∀ i j, (A i j).natDegree ≤ b)
    (hcount : Fintype.card J * (b + d + 1) < N * (d + 1)) :
    ∃ x : Fin N → F[X], x ≠ 0 ∧ (∀ i, A.mulVec x (rowIndex i) = 0) ∧
      ∀ j, (x j).natDegree ≤ d := by
  classical
  let forget (v : Fin N → degreeLT F (d + 1)) : Fin N → F[X] := fun j => (v j).1
  let T : (Fin N → degreeLT F (d + 1)) →ₗ[F] (J → degreeLT F (b + d + 1)) :=
    { toFun := fun v i => ⟨A.mulVec (forget v) (rowIndex i), by
        apply mem_filtered_iff.mpr
        change (∑ j, A (rowIndex i) j * (v j).1).natDegree ≤ b + d
        apply natDegree_sum_le_of_forall_le
        intro j _
        exact natDegree_mul_le_of_le (hdeg _ _) (mem_filtered_iff.mp (v j).2)⟩
      map_add' := by
        intro v w
        funext i
        apply Subtype.ext
        exact congrFun (A.mulVec_add (forget v) (forget w)) (rowIndex i)
      map_smul' := by
        intro c v
        funext i
        apply Subtype.ext
        exact congrFun (A.mulVec_smul c (forget v)) (rowIndex i) }
  have dim (k : ℕ) : Module.finrank F (degreeLT F k) = k := by
    simpa using Module.finrank_eq_card_basis (degreeLT.basis F k)
  have hker : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi_fintype, dim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hcount
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨forget v, ?_, ?_, fun j => mem_filtered_iff.mp (v j).2⟩
  · intro h
    apply hv0
    funext j
    exact Subtype.ext (congrFun h j)
  · intro i
    have heq : T v = 0 := hv
    exact congrArg Subtype.val (congrFun heq i)

/-- Dividing by the generator of the coordinate ideal gives a Bézout identity. -/
private theorem primitive_kernel {F I : Type*} [Field F] {N d : ℕ}
    (A : Matrix I (Fin N) F[X]) (x : Fin N → F[X]) (hx : x ≠ 0)
    (hker : A.mulVec x = 0) (hdeg : ∀ j, (x j).natDegree ≤ d) :
    ∃ v : Fin N → F[X], A.mulVec v = 0 ∧ (∀ j, (v j).natDegree ≤ d) ∧
      ∃ c : Fin N → F[X], ∑ j, c j * v j = 1 := by
  classical
  let S : Ideal F[X] := Ideal.span (Set.range x)
  let g := Submodule.IsPrincipal.generator S
  have hdvd (j : Fin N) : g ∣ x j :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd S).mp (Ideal.subset_span ⟨j, rfl⟩)
  choose v hv using hdvd
  have hg : g ≠ 0 := by
    intro h
    apply hx
    funext j
    simpa [h] using hv j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show g ∈ Ideal.span (Set.range x) from Submodule.IsPrincipal.generator_mem S)
  refine ⟨v, ?_, ?_, c, ?_⟩
  · have hscale : x = g • v := funext hv
    rw [hscale, A.mulVec_smul] at hker
    funext i
    have hi : g * A.mulVec v i = 0 := congrFun hker i
    exact (mul_eq_zero.mp hi).resolve_left hg
  · intro j
    by_cases hj : v j = 0
    · simp [hj]
    · have h := hdeg j
      rw [hv j, natDegree_mul hg hj] at h
      exact (Nat.le_add_left _ _).trans h
  · apply mul_left_cancel₀ hg
    calc
      g * (∑ j, c j * v j) = ∑ j, c j * x j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hv j]
        ac_rfl
      _ = g := hc
      _ = g * 1 := (mul_one _).symm

/-- Corollary 3.12 (equal costs). -/
theorem _root_.solution.{u, w} {F : Type u} [Field F] {I : Type w} [Fintype I] (N R b : ℕ)
    (A : Matrix I (Fin N) F[X])
    (hrank : (A.map (algebraMap F[X] (RatFunc F))).rank = R) (hRN : R < N)
    (hdeg : ∀ i j, (A i j).natDegree ≤ b) :
    ∃ v : Fin N → F[X], A.mulVec v = 0 ∧
      (∀ p : F[X], (∀ j, p ∣ v j) → IsUnit p) ∧
      (∀ j, (v j).natDegree ≤ R * b / (N - R)) ∧
      ∀ (K : Type u) [Field K] [Algebra F K] (z : K), (fun j => aeval z (v j)) ≠ 0 := by
  classical
  let φ := algebraMap F[X] (RatFunc F)
  let B := A.map φ
  obtain ⟨J, a, ha, hspan, hind⟩ := exists_linearIndependent' (RatFunc F) B.row
  letI : Finite J := Finite.of_injective a ha
  letI : Fintype J := Fintype.ofFinite J
  have hcard : Fintype.card J = R := calc
    Fintype.card J = Module.finrank (RatFunc F)
        (Submodule.span (RatFunc F) (Set.range (B.row ∘ a))) := (finrank_span_eq_card hind).symm
    _ = B.rank := by rw [hspan, B.rank_eq_finrank_span_row]
    _ = R := hrank
  let d := R * b / (N - R)
  have hfloor : R * b < (N - R) * (d + 1) :=
    Nat.lt_mul_div_succ (R * b) (Nat.sub_pos_of_lt hRN)
  have hcount : Fintype.card J * (b + d + 1) < N * (d + 1) := calc
    Fintype.card J * (b + d + 1) = R * b + R * (d + 1) := by rw [hcard]; ring
    _ < (N - R) * (d + 1) + R * (d + 1) := Nat.add_lt_add_right hfloor _
    _ = N * (d + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hRN.le]
  obtain ⟨x, hx, hrows, hxd⟩ := filtered_kernel A a hdeg hcount
  -- The dot product with the mapped vector vanishes on the entire rational row span.
  let L : (Fin N → RatFunc F) →ₗ[RatFunc F] RatFunc F :=
    (dotProductBilin (RatFunc F) (RatFunc F)).flip (φ ∘ x)
  have hmap (i : I) : φ (A.mulVec x i) = L (B.row i) := φ.map_mulVec A x i
  have hle : Submodule.span (RatFunc F) (Set.range B.row) ≤ LinearMap.ker L := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (B.row (a j)) = 0
    rw [← hmap, hrows, map_zero]
  have hfull : A.mulVec x = 0 := by
    funext i
    have hi : L (B.row i) = 0 := hle (Submodule.subset_span ⟨i, rfl⟩)
    apply RatFunc.algebraMap_injective F
    change φ (A.mulVec x i) = φ 0
    rw [hmap, hi, map_zero]
  obtain ⟨v, hv, hvd, c, hc⟩ := primitive_kernel A x hx hfull hxd
  refine ⟨v, hv, ?_, hvd, ?_⟩
  · intro p hp
    apply isUnit_of_dvd_one
    rw [← hc]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hp j) (c j)
  · intro K _ _ z hz
    have hz' (j : Fin N) : aeval z (v j) = 0 := congrFun hz j
    have h := congrArg (fun p : F[X] => aeval z p) hc
    simpa [map_sum, hz'] using h

end RSBeyondJohnson.FirstOrder
