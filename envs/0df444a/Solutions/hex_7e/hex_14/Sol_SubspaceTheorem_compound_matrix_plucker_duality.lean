-- Prove2me | solution 1 for SubspaceTheorem.compound_matrix_plucker_duality
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:37:48.983875+00:00
-- url     : https://prove2.me/submissions/f17ef753-a7d8-436e-893b-aa03364fd03b

import Mathlib
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

/-!
# Counting occurrences in increasing tuples

Each ordinary index occurs in exactly the same number of increasing
tuples. The resulting exponent will count diagonal factors and the
number of times each gauge is used.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The increasing tuples are counted by the corresponding binomial coefficient. -/
theorem compound_index_card {n r : ℕ} :
    Fintype.card (Fin r ↪o Fin n) = Nat.choose n r := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Set.powersetCard.ofFinEmbEquiv :
      (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r), Set.powersetCard.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A nonempty proper tuple has at least two possible index sets. -/
theorem compound_index_two {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    2 ≤ Fintype.card (Fin r ↪o Fin n) := by
  rw [compound_index_card]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hr.trans hrn).ne'
  rw [Nat.choose_succ_succ]
  exact Nat.add_le_add (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- The subset of the ordinary index type selected by an increasing tuple. -/
def tuple_set {n r : ℕ} (J : Fin r ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.map J.toEmbedding

/-- Increasing tuples with a given member correspond to subsets containing its singleton. -/
theorem tuple_card {n r : ℕ} (hr : 0 < r) (i : Fin n) :
    (Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)).card =
      Nat.choose (n-1) (r-1) := by
  classical
  let e : (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r :=
    Set.powersetCard.ofFinEmbEquiv
  have he (J) : (e J).val = tuple_set J := rfl
  let U := (Finset.univ.erase i).powersetCard (r-1)
  have hU : U.card = (n-1).choose (r-1) := by
    dsimp only [U]
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  refine Eq.trans ?_ hU
  apply Finset.card_bij (fun J _ => (tuple_set J).erase i)
  · intro J hJ
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hJ).2, ← he]
    exact congrArg (fun z => z-1) (e J).property
  · intro J hJ K hK hjk
    have ht := congrArg (fun s : Finset (Fin n) => insert i s) hjk
    change insert i ((tuple_set J).erase i) = insert i ((tuple_set K).erase i) at ht
    rw [Finset.insert_erase (Finset.mem_filter.mp hJ).2,
      Finset.insert_erase (Finset.mem_filter.mp hK).2] at ht
    exact e.injective (Subtype.ext ht)
  · intro s hs
    obtain ⟨hu, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hi : i ∉ s := fun h => (Finset.notMem_erase i _) (hu h)
    have hsize : (insert i s).card = r := by rw [Finset.card_insert_of_notMem hi, hcard]; omega
    let v : Set.powersetCard (Fin n) r := ⟨insert i s, hsize⟩
    have hv : tuple_set (e.symm v) = insert i s := congrArg Subtype.val (e.apply_symm_apply v)
    refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hv]
      exact Finset.mem_insert_self _ _
    · rw [hv, Finset.erase_insert hi]

/-- Multiplying every tuple product counts every factor with the same multiplicity. -/
theorem compound_prod {M : Type*} [CommMonoid M] {n r : ℕ}
    (hr : 0 < r) (a : Fin n → M) :
    (∏ J : Fin r ↪o Fin n, ∏ t : Fin r, a (J t)) =
      (∏ i : Fin n, a i) ^ Nat.choose (n-1) (r-1) := by
  classical
  let S := fun i : Fin n =>
    Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)
  have he (J : Fin r ↪o Fin n) : (∏ t, a (J t)) = ∏ i ∈ tuple_set J, a i :=
    (Finset.prod_map Finset.univ J.toEmbedding a).symm
  simp_rw [he]
  rw [Finset.prod_comm' (s' := S) (t' := Finset.univ) (f := fun _ i => a i)
    (by intro J i; simp [S]), ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, tuple_card hr]

/-- The sum of the tuple weights is the same multiple of the input sum. -/
theorem compound_sum {M : Type*} [AddCommMonoid M] {n r : ℕ}
    (hr : 0 < r) (a : Fin n → M) :
    (∑ J : Fin r ↪o Fin n, ∑ t : Fin r, a (J t)) =
      Nat.choose (n-1) (r-1) • (∑ i : Fin n, a i) := by
  classical
  let S := fun i : Fin n =>
    Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)
  have he (J : Fin r ↪o Fin n) : (∑ t, a (J t)) = ∑ i ∈ tuple_set J, a i :=
    (Finset.sum_map Finset.univ J.toEmbedding a).symm
  simp_rw [he]
  rw [Finset.sum_comm' (s' := S) (t' := Finset.univ) (f := fun _ i => a i)
    (by intro J i; simp [S]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, tuple_card hr]

end SubspaceTheorem

/-!
# Diagonals and algebraic entries of the compound

The only nonzero minors of a diagonal matrix are principal.
A compound entry is algebraic when all original entries are.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Distinct increasing tuples differ at an index missing from the second image. -/
theorem tuple_missing {n r : ℕ} {I J : Fin r ↪o Fin n} (hne : I ≠ J) :
    ∃ t, ∀ u, I t ≠ J u := by
  by_contra! h
  have hsub : tuple_set I ⊆ tuple_set J := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj⟩ := h i
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
  have he := Finset.eq_of_subset_of_card_le hsub (by simp [tuple_set])
  exact hne (Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext he))

/-- A diagonal matrix induces a diagonal action with the subset products as entries. -/
theorem compound_diagonal {R : Type*} [CommRing R] {n r : ℕ} (d : Fin n → R) :
    compoundMatrix (r := r) (Matrix.diagonal d) =
      Matrix.diagonal (fun J : Fin r ↪o Fin n => ∏ i, d (J i)) := by
  classical
  ext I J
  rw [Matrix.diagonal_apply]
  change ((Matrix.diagonal d).submatrix I J).det = _
  split
  · next h =>
    subst J
    rw [Matrix.submatrix_diagonal d I I.injective, Matrix.det_diagonal]
    rfl
  · next h =>
    obtain ⟨i, hi⟩ := tuple_missing h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (hi j)]

/-- The compound determinant on diagonal matrices is a binomial power. -/
theorem det_compound_diagonal {R : Type*} [CommRing R] {n r : ℕ}
    (hr : 0 < r) (d : Fin n → R) :
    (compoundMatrix (r := r) (Matrix.diagonal d)).det =
      (Matrix.diagonal d).det ^ Nat.choose (n-1) (r-1) := by
  rw [compound_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, compound_prod hr]

/-- The minors of a matrix with algebraic entries are algebraic at every place. -/
theorem compoundMatrixFin_isAlgebraic {R : Type*} [CommRing R] [Algebra ℚ R]
    {n r : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) :
    ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) A i j) := by
  intro i j
  let e := (compoundEquiv n r).symm
  change IsAlgebraic ℚ (A.submatrix (e i) (e j)).det
  exact (IsIntegral.det fun a b => (hA (e i a) (e j b)).isIntegral).isAlgebraic

end SubspaceTheorem

/-!
# Compound matrices as exterior power maps

The exterior power basis of the standard function basis is indexed by
the increasing embeddings that also index the compound matrix.
The coordinate pairing evaluates each matrix entry as its minor.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped Matrix

/-- The exterior power map has the minors of the original matrix as its entries. -/
theorem compoundMatrix_eq_toMatrix {R : Type*} [CommRing R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    let e : (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r :=
      Set.powersetCard.ofFinEmbEquiv
    let b := ((Pi.basisFun R (Fin n)).exteriorPower r).reindex e.symm
    compoundMatrix (r := r) A =
      LinearMap.toMatrix b b (exteriorPower.map r A.mulVecLin) := by
  classical
  dsimp only
  ext I J
  rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  change (A.submatrix I J).det = _
  rw [← Matrix.det_transpose (A.submatrix I J)]
  congr 1
  ext u v
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Module.Basis.coord_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- Exterior power functoriality gives the product formula for compound matrices. -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    compoundMatrix (r := r) (A * B) =
      compoundMatrix (r := r) A * compoundMatrix (r := r) B := by
  classical
  rw [compoundMatrix_eq_toMatrix (r := r) (A*B),
    compoundMatrix_eq_toMatrix (r := r) A, compoundMatrix_eq_toMatrix (r := r) B,
    Matrix.mulVecLin_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

/-- The compound of the identity is the identity on exterior coordinates. -/
theorem compoundMatrix_one {R : Type*} [CommRing R] {n r : ℕ} :
    compoundMatrix (r := r) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  rw [compoundMatrix_eq_toMatrix (r := r), Matrix.mulVecLin_one, exteriorPower.map_id,
    LinearMap.toMatrix_id]

end SubspaceTheorem

/-!
# The determinant of a compound matrix

A transvection is conjugate to its square by doubling one row
coordinate. Its compound therefore has determinant one. Diagonal
matrices give the exponent by counting appearances in the minors.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open Matrix

/-- An invertible matrix induces an invertible compound matrix. -/
theorem compound_det_nonzero {K : Type*} [Field K] {n : ℕ} (r : ℕ)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    (compoundMatrix (r := r) A).det ≠ 0 := by
  have h : (compoundMatrix (r := r) A).det * (compoundMatrix (r := r) A⁻¹).det = 1 := by
    rw [← det_mul, ← compoundMatrix_mul, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
      compoundMatrix_one, det_one]
  exact left_ne_zero_of_mul_eq_one h

/-- Doubling a single coordinate intertwines a transvection with its square. -/
private theorem diagonal_twice {K : Type*} [Field K] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : K) :
    let D : Matrix (Fin n) (Fin n) K := diagonal (fun a => if a = i then 2 else 1)
    D * transvection i j c = transvection i j c * transvection i j c * D := by
  intro D
  rw [transvection_mul_transvection_same i j hij]
  ext a b
  dsimp only [D]
  rw [diagonal_mul, mul_diagonal]
  simp only [transvection, Matrix.add_apply, one_apply, single_apply]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp [hij, hij.symm, two_mul]
  rw [if_neg h, if_neg h, add_zero]
  by_cases he : a = b
  · subst b
    simp
  simp [he]

/-- The compound determinant is one on every elementary transvection. -/
theorem det_compound_transvection {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (r : ℕ) (i j : Fin n) (hij : i ≠ j) (c : K) :
    (compoundMatrix (r := r) (transvection i j c)).det = 1 := by
  let D : Matrix (Fin n) (Fin n) K := diagonal (fun a => if a = i then 2 else 1)
  have hd : D.det ≠ 0 := by
    dsimp only [D]
    rw [det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    split <;> norm_num
  let T := transvection i j c
  have ht : T.det ≠ 0 := by rw [show T.det = 1 from det_transvection_of_ne i j hij c]; exact one_ne_zero
  have he : D * T = T * T * D := diagonal_twice i j hij c
  have hh := congrArg (fun M => (compoundMatrix (r := r) M).det) he
  change (compoundMatrix (r := r) (D * T)).det = (compoundMatrix (r := r) (T * T * D)).det at hh
  simp only [compoundMatrix_mul, det_mul] at hh
  have hx := compound_det_nonzero r hd
  have hy := compound_det_nonzero r ht
  rw [mul_comm] at hh
  exact (mul_left_cancel₀ hy ((mul_one _).trans (mul_right_cancel₀ hx hh))).symm

/-- The binomial power law extends from the diagonal and elementary matrices. -/
theorem compound_det {K : Type*} [Field K] [CharZero K] {n r : ℕ}
    (hr : 0 < r) (A : Matrix (Fin n) (Fin n) K) :
    (compoundMatrix (r := r) A).det = A.det ^ Nat.choose (n-1) (r-1) := by
  apply diagonal_transvection_induction (fun M =>
    (compoundMatrix (r := r) M).det = M.det ^ Nat.choose (n-1) (r-1)) A
  · exact fun d _ => det_compound_diagonal hr d
  · intro t
    rw [t.det, one_pow]
    exact det_compound_transvection r t.i t.j t.hij t.c
  · intro U V hU hV
    rw [compoundMatrix_mul, det_mul, det_mul, hU, hV, mul_pow]

/-- Reindexing the rows and columns by the same equivalence preserves the determinant. -/
theorem compoundMatrixFin_det {K : Type*} [Field K] [CharZero K] {n r : ℕ}
    (hr : 0 < r) (A : Matrix (Fin n) (Fin n) K) :
    (compoundMatrixFin (r := r) A).det = A.det ^ Nat.choose (n-1) (r-1) := by
  rw [compoundMatrixFin, det_reindex_self, compound_det hr]

end SubspaceTheorem

/-!
# Vanishing replacement minors

An injection from a finite ordered index set can be sorted by a
permutation. This identifies every replacement minor with a minor
on the original order-embedding indices.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- An injective list is the increasing enumeration of its image after a permutation. -/
theorem orderEmb_perm_of_injective {n r : ℕ} (f : Fin r → Fin n)
    (hf : Function.Injective f) :
    ∃ (J : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), f = J ∘ σ := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hs : s.card = r := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g (i : Fin r) : s := ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨s.orderEmbOfFin hs, (Equiv.ofBijective g hg).trans (s.orderIsoOfFin hs).symm.toEquiv, ?_⟩
  funext i
  change f i = s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm (g i))
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- Vanishing top-row minors force the entries below the cut in all earlier columns to vanish. -/
theorem compound_top_minor_vanish {F : Type*} [Field F] {n k : ℕ} (hkn : k < n)
    (A : Matrix (Fin n) (Fin n) F)
    (hdiag : compoundMatrix A (compoundTopEmb n k hkn.le) (compoundTopEmb n k hkn.le) ≠ 0)
    (hrow : ∀ J : Fin (n-k) ↪o Fin n, J ≠ compoundTopEmb n k hkn.le →
      compoundMatrix A (compoundTopEmb n k hkn.le) J = 0) :
    ∀ i j : Fin n, k ≤ i.val → j.val < k → A i j = 0 := by
  let T := compoundTopEmb n k hkn.le
  let B := A.submatrix T T
  have hB : B.det ≠ 0 := hdiag
  intro i j hi hj
  let x (a : Fin (n-k)) := A (T a) j
  have hjnot : j ∉ Set.range T := by
    rintro ⟨a, ha⟩
    have hc := congrArg Fin.val ha
    change k + a.val = j.val at hc
    omega
  have hcr : B.cramer x = 0 := by
    funext t
    rw [Matrix.cramer_apply, Pi.zero_apply]
    let f : Fin (n-k) → Fin n := Function.update T t j
    have hf : Function.Injective f := by
      intro a b hab
      by_cases ha : a = t
      · subst a
        by_cases hb : b = t
        · exact hb.symm
        · exact (hjnot ⟨b, by simpa [f, Function.update_of_ne hb] using hab.symm⟩).elim
      · by_cases hb : b = t
        · subst b
          exact (hjnot ⟨a, by simpa [f, Function.update_of_ne ha] using hab⟩).elim
        · exact T.injective (by simpa [f, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
    obtain ⟨J, σ, hσ⟩ := orderEmb_perm_of_injective f hf
    have hJ : J ≠ T := by
      intro he
      exact hjnot ⟨σ t, by simpa [f, he, Function.comp_apply] using (congrFun hσ t).symm⟩
    have hu : B.updateCol t x = A.submatrix T f := by
      ext a b
      by_cases hb : b = t
      · subst b
        simp [B, x, f]
      · simp [B, x, f, hb, Function.update_of_ne]
    have hp : A.submatrix T f = (A.submatrix T J).submatrix id σ := by
      ext a b
      change A (T a) (f b) = A (T a) (J (σ b))
      rw [hσ]
      rfl
    have hz : (A.submatrix T J).det = 0 := hrow J hJ
    rw [hu, hp, Matrix.det_permute', hz, mul_zero]
  have hx : B.det • x = 0 := by
    rw [← Matrix.mulVec_cramer, hcr, Matrix.mulVec_zero]
  let t : Fin (n-k) := ⟨i.val-k, by omega⟩
  have ht : T t = i := by
    apply Fin.ext
    change k + (i.val - k) = i.val
    omega
  have hz : B.det * x t = 0 := congrFun hx t
  simpa [x, ht] using (mul_eq_zero.mp hz).resolve_left hB

end SubspaceTheorem

/-!
# Recovering the prefix span from a compound hyperplane

The top compound coordinate of an inverse change of frame detects
the omitted compound column. Vanishing of the other coordinates
forces the corresponding entries below the original cut to vanish.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- The given rational frame written as the columns of a square matrix. -/
private def recoveryFrame {n : ℕ} (v : Fin n → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => v j i

/-- An independent rational frame gives a matrix with nonzero determinant. -/
private theorem recovery_frame_det_ne_zero {n : ℕ} (v : Fin n → Fin n → ℚ)
    (hv : LinearIndependent ℚ v) : (recoveryFrame v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hAx⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := recoveryFrame v)).mpr h
  apply hx
  apply hv.fintypeLinearCombination_injective
  ext i
  have hi := congrFun hAx i
  simpa [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, recoveryFrame, mul_comm] using hi

/-- An invertible matrix with no other entry in the top compound row has nonzero top compound minor. -/
theorem compound_top_row_zero_below_cut {F : Type*} [Field F] {n k : ℕ} (hkn : k < n)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0)
    (hrow : ∀ J : Fin (n-k) ↪o Fin n, J ≠ compoundTopEmb n k hkn.le →
      compoundMatrix A (compoundTopEmb n k hkn.le) J = 0) :
    ∀ i j : Fin n, k ≤ i.val → j.val < k → A i j = 0 := by
  let T := compoundTopEmb n k hkn.le
  have hright : compoundMatrix (r := n-k) A * compoundMatrix (r := n-k) A⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
      compoundMatrix_one]
  apply compound_top_minor_vanish hkn A _ hrow
  intro hzero
  have hfull : ∀ J : Fin (n-k) ↪o Fin n, compoundMatrix A T J = 0 := by
    intro J
    by_cases hJ : J = T
    · simpa only [hJ] using hzero
    · exact hrow J hJ
  have he := congrArg (fun M : Matrix (Fin (n-k) ↪o Fin n) (Fin (n-k) ↪o Fin n) F => M T T) hright
  simp [Matrix.mul_apply, hfull] at he

/-- A block of zero coordinates in the change of frame puts the earlier columns in the prefix span. -/
private theorem recovery_prefix_span_of_matrix {n k : ℕ} {v w : Fin n → Fin n → ℚ}
    (A : Matrix (Fin n) (Fin n) ℚ) (he : recoveryFrame w = recoveryFrame v * A)
    (hz : ∀ i j : Fin n, k ≤ i.val → j.val < k → A i j = 0) :
    Submodule.span ℚ (w '' {j : Fin n | j.val < k}) ≤
      Submodule.span ℚ (v '' {j : Fin n | j.val < k}) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  have hcomb : w j = ∑ i, A i j • v i := by
    funext t
    have ht := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M t j) he
    simpa [recoveryFrame, Matrix.mul_apply, mul_comm] using ht
  rw [hcomb]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [hz i j (Nat.le_of_not_lt hi) hj, zero_smul]
    exact Submodule.zero_mem _

/-- Restricting an independent frame to a proper prefix gives a proper span. -/
private theorem recovery_prefix_span_ne_top {n k : ℕ} (hkn : k < n) (v : Fin n → Fin n → ℚ)
    (hv : LinearIndependent ℚ v) : Submodule.span ℚ (v '' {j : Fin n | j.val < k}) ≠ ⊤ := by
  let c : Fin k → Fin n := Fin.castLE hkn.le
  have hh : Set.range (v ∘ c) = v '' {j : Fin n | j.val < k} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨c j, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, congrArg v (Fin.ext rfl)⟩
  intro h
  have hf := finrank_span_eq_card (hv.comp c (Fin.castLE_injective _))
  rw [hh, h] at hf
  have heq : n = k := by simpa only [finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] using hf
  exact hkn.ne heq.symm

/-- Inclusion of compound hyperplanes implies inclusion of the corresponding prefix spans. -/
theorem compound_prefix_span_le {n k : ℕ} (hkn : k < n)
    {v w : Fin n → Fin n → ℚ} (hv : LinearIndependent ℚ v)
    (hw : LinearIndependent ℚ w)
    (h : compoundHyperplaneFin hkn w ≤ compoundHyperplaneFin hkn v) :
    Submodule.span ℚ (w '' {j : Fin n | j.val < k}) ≤
      Submodule.span ℚ (v '' {j : Fin n | j.val < k}) := by
  let E := Fin (n-k) ↪o Fin n
  let e := compoundEquiv n (n-k)
  let T := compoundTopEmb n k hkn.le
  let V := recoveryFrame v
  let W := recoveryFrame w
  let A := V⁻¹ * W
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (recovery_frame_det_ne_zero v hv)
  have hA : A.det ≠ 0 := by
    change (V⁻¹ * W).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det V hV).ne_zero (recovery_frame_det_ne_zero w hw)
  let P : Matrix E E ℚ := compoundMatrix V⁻¹
  let f : (Fin (Fintype.card E) → ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj T).comp (P.mulVecLin.comp (LinearEquiv.funCongrLeft ℚ ℚ e).toLinearMap)
  have hform (u : Fin n → Fin n → ℚ) (J : E) :
      f (compoundVecFin u J) = (P * compoundMatrix (r := n-k) (recoveryFrame u)) T J := by
    change P.mulVec (fun I => compoundVecFin u J (e I)) T = _
    have he : (fun I => compoundVecFin u J (e I)) =
        fun I => (compoundMatrix (r := n-k) (recoveryFrame u)) I J := by
      funext I
      change compoundVec u J (e.symm (e I)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [he]
    rfl
  have hPV : P * compoundMatrix V = 1 := by
    change compoundMatrix (r := n-k) V⁻¹ * compoundMatrix V = 1
    rw [← compoundMatrix_mul, Matrix.nonsing_inv_mul V hV, compoundMatrix_one]
  have hker : compoundHyperplaneFin hkn v ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨J, hJ, rfl⟩
    have hne : J ≠ T := hJ
    change f (compoundVecFin v J) = 0
    rw [hform, hPV]
    simp [Ne.symm hne]
  have hrow (J : E) (hJ : J ≠ T) : compoundMatrix A T J = 0 := by
    have hmem : compoundVecFin w J ∈ compoundHyperplaneFin hkn w :=
      Submodule.subset_span ⟨J, hJ, rfl⟩
    have hz := LinearMap.mem_ker.mp (hker (h hmem))
    rw [hform] at hz
    change (compoundMatrix (r := n-k) V⁻¹ * compoundMatrix (r := n-k) W) T J = 0 at hz
    rwa [← compoundMatrix_mul] at hz
  have hwv : W = V * A := by
    change W = V * (V⁻¹ * W)
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]
  exact recovery_prefix_span_of_matrix A hwv (compound_top_row_zero_below_cut hkn A hA hrow)

/-- Each compound hyperplane realized by an independent frame determines its proper prefix span. -/
theorem compound_recover {n k : ℕ} (hkn : k < n) :
    let N := Fintype.card (Fin (n-k) ↪o Fin n)
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) =
          Submodule.span ℚ (v '' {j : Fin n | j.val < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.val < k}) ≠ ⊤ := by
  classical
  let N := Fintype.card (Fin (n-k) ↪o Fin n)
  let recover (H : Submodule ℚ (Fin N → ℚ)) : Submodule ℚ (Fin n → ℚ) :=
    if h : ∃ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v ∧ compoundHyperplaneFin hkn v = H then
      Submodule.span ℚ (h.choose '' {j : Fin n | j.val < k})
    else ⊥
  refine ⟨recover, fun v hv => ⟨?_, recovery_prefix_span_ne_top hkn v hv⟩⟩
  have h : ∃ w : Fin n → Fin n → ℚ, LinearIndependent ℚ w ∧
      compoundHyperplaneFin hkn w = compoundHyperplaneFin hkn v := ⟨v, hv, rfl⟩
  dsimp only [recover]
  rw [dif_pos h]
  exact le_antisymm
    (compound_prefix_span_le hkn hv h.choose_spec.1 h.choose_spec.2.le)
    (compound_prefix_span_le hkn h.choose_spec.1 hv h.choose_spec.2.ge)

end SubspaceTheorem

/-!
# Algebraic forms and recovery of a proper prefix span

The determinant character applies at all listed places. Recovery
uses only the two rational frames and their exterior hyperplanes.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The compound forms preserve determinant one and determine the small subspace. -/
theorem compound_duality
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    2 ≤ N ∧
    (compoundMatrixFin (r := r) L_inf).det = 1 ∧
    (∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) L_inf i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      (compoundMatrixFin (r := r) (L_p p)).det = 1 ∧
      ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) (L_p p) i j)) ∧
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) = Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤ := by
  intro r N
  have hr : 0 < r := Nat.sub_pos_of_lt hkn
  have hlt : r < n := Nat.sub_lt (by omega) hk1
  refine ⟨compound_index_two hr hlt, ?_, compoundMatrixFin_isAlgebraic L_inf hL_inf_alg,
    ?_, compound_recover hkn⟩
  · rw [compoundMatrixFin_det hr, hL_inf_det, one_pow]
  intro p inst hp
  refine ⟨?_, compoundMatrixFin_isAlgebraic (L_p p) (hL_p_alg p hp)⟩
  rw [compoundMatrixFin_det hr, hL_p_det p hp, one_pow]

end SubspaceTheorem

open SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    2 ≤ N ∧
    (compoundMatrixFin (r := r) L_inf).det = 1 ∧
    (∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) L_inf i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      (compoundMatrixFin (r := r) (L_p p)).det = 1 ∧
      ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) (L_p p) i j)) ∧
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) = Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤ := by
  exact SubspaceTheorem.compound_duality n hn k hk1 hkn S hS L_inf hL_inf_alg hL_inf_det
    L_p hL_p_alg hL_p_det
