-- Prove2me | solution 1 for EPRPhase.claim_11_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:19.646489+00:00
-- url     : https://prove2.me/submissions/5d44e8ed-2f1d-4f91-8591-3fc78c6366f2

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigDesc_zero_eq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (h : 0 < Fintype.card ι) :
    eigDesc A 0 = hA.eigenvalues₀ ⟨0, h⟩ := by
  unfold eigDesc
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    rfl
  rw [hre] at h1
  have h2 : (A.charpoly.roots.sort (· ≥ ·)).getD 0 0 = (List.ofFn hA.eigenvalues₀).getD 0 0 := by
    rw [← h1]
  rw [h2]
  simp [List.getD_eq_getElem?_getD, h]

private lemma eig_le_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  apply hA.eigenvalues₀_antitone
  exact Nat.zero_le _

private lemma exists_eig_eq_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) [Nonempty ι] :
    ∃ i, hA.eigenvalues i = eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, h⟩, ?_⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  simp

private lemma psd_sub (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ∀ i, hA.eigenvalues i ≤ c) : (c • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  have h1 : c • (1 : Matrix ι ι ℝ) - A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => c - hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary), ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, Unitary.conjStarAlgAut_apply]
  have hd : (diagonal (fun i => c - hA.eigenvalues i)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simpa using hc i)
  have := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  simpa [Matrix.star_eq_conjTranspose] using this

private lemma quad_form (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ v) = c * (v ⬝ᵥ v) - v ⬝ᵥ (A *ᵥ v) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, star_trivial, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- For a symmetric entrywise-nonnegative matrix, the entrywise absolute value of a top
eigenvector is again a top eigenvector. -/
private lemma abs_eigvec (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j)
    (x : ι → ℝ) (hx : A *ᵥ x = eigDesc A 0 • x) :
    A *ᵥ (fun i => |x i|) = eigDesc A 0 • (fun i => |x i|) := by
  set c := eigDesc A 0
  have hB := psd_sub A hA c (eig_le_eigDesc A hA)
  set y : ι → ℝ := fun i => |x i|
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [dotProduct, y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← sq, sq_abs]
  have hle : x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, mulVec, y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |x i| * (A i j * |x j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]
  have hx0 : star x ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ x) = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hx, sub_self, dotProduct_zero]
  have hy0 : star y ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ y) = 0 := by
    apply le_antisymm
    · rw [quad_form, hyy]
      rw [quad_form] at hx0
      linarith
    · exact hB.dotProduct_mulVec_nonneg y
  have h3 := (hB.dotProduct_mulVec_zero_iff y).mp hy0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h3
  exact h3.symm

end Spectral

private theorem diag_le_eigDesc_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i : ι) : A i i ≤ eigDesc A 0 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    apply Multiset.map_congr rfl
    intro x _
    simp
  rw [hre] at hsort
  have h0 : eigDesc A 0 = hA.eigenvalues₀ ⟨0, hcard⟩ := by
    unfold eigDesc
    rw [hsort]
    simp [List.getD_eq_getElem?_getD, hcard]
  rw [h0]
  set lmax := hA.eigenvalues₀ ⟨0, hcard⟩ with hlmax
  have hle : ∀ k, hA.eigenvalues k ≤ lmax := by
    intro k
    unfold IsHermitian.eigenvalues
    apply hA.eigenvalues₀_antitone
    exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hAii : A i i = ∑ k, U i k * hA.eigenvalues k * U i k := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal, U]
  have h1 : ∑ k, U i k * U i k = 1 := by
    have := congrFun (congrFun hU i) i
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  calc A i i = ∑ k, U i k * hA.eigenvalues k * U i k := hAii
    _ ≤ ∑ k, U i k * lmax * U i k := by
        apply Finset.sum_le_sum
        intro k _
        have := hle k
        nlinarith [mul_self_nonneg (U i k)]
    _ = lmax * ∑ k, U i k * U i k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = lmax := by rw [h1, mul_one]


/-- Weighted Gershgorin (Schur) bound for the quadratic form of a symmetric entrywise
nonnegative matrix on vectors supported in `S`. -/
private lemma quad_weighted {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hsym : ∀ i j, M i j = M j i) (hnn : ∀ i j, 0 ≤ M i j)
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (R : ℝ)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, M i j * w j ≤ R * w i)
    (x : ι → ℝ) (hx : ∀ i, i ∉ S → x i = 0) :
    x ⬝ᵥ (M *ᵥ x) ≤ R * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ (M *ᵥ x) = ∑ i ∈ S, ∑ j ∈ S, x i * M i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      simp [hx i hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      simp [hx j hj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : x ⬝ᵥ x = ∑ i ∈ S, x i ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx i hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm : ∀ i ∈ S, ∀ j ∈ S, x i * M i j * x j ≤
      M i j * (w j / w i * x i ^ 2 + w i / w j * x j ^ 2) / 2 := by
    intro i hi j hj
    have hwi := hw i hi
    have hwj := hw j hj
    have key : 2 * (x i * x j) ≤ w j / w i * x i ^ 2 + w i / w j * x j ^ 2 := by
      have h0 : 0 ≤ (w j * x i - w i * x j) ^ 2 / (w i * w j) := by positivity
      have expand : (w j * x i - w i * x j) ^ 2 / (w i * w j) =
          w j / w i * x i ^ 2 + w i / w j * x j ^ 2 - 2 * (x i * x j) := by
        field_simp
        ring
      linarith
    have := hnn i j
    nlinarith
  rw [h1, h2]
  calc ∑ i ∈ S, ∑ j ∈ S, x i * M i j * x j
      ≤ ∑ i ∈ S, ∑ j ∈ S, M i j * (w j / w i * x i ^ 2 + w i / w j * x j ^ 2) / 2 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = ∑ i ∈ S, (x i ^ 2 / w i) * ∑ j ∈ S, M i j * w j := by
        have hsplit : ∀ i ∈ S, ∀ j ∈ S, M i j * (w j / w i * x i ^ 2 + w i / w j * x j ^ 2) / 2 =
            M i j * w j / w i * x i ^ 2 / 2 + M j i * w i / w j * x j ^ 2 / 2 := by
          intro i _ j _
          rw [hsym j i]
          ring
        rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit i hi j hj]
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => M j i * w i / w j * x j ^ 2 / 2)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := hw i hi
        field_simp
        ring
    _ ≤ ∑ i ∈ S, (x i ^ 2 / w i) * (R * w i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := hw i hi
        exact mul_le_mul_of_nonneg_left (hrow i hi) (by positivity)
    _ = R * ∑ i ∈ S, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := hw i hi
        field_simp

private lemma Nmat_symm (a : ℝ) (L k : ℕ) (i j : Fin (k + 1)) : Nmat a L k i j = Nmat a L k j i := by
  unfold Nmat
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h1 : j.val = i.val + 1
    · rw [if_pos h1]
      have h2 : ¬ (i.val = j.val + 1) := by omega
      rw [if_neg h2, if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : i.val = j.val + 1
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1]

private lemma Nmat_nonneg (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (hk : k + 1 ≤ L) (i j : Fin (k + 1)) :
    0 ≤ Nmat a L k i j := by
  unfold Nmat
  split_ifs with h1 h2 h3
  · unfold Ndiag
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hkL : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
    apply mul_nonneg ha
    apply add_nonneg
    · apply mul_nonneg <;> linarith
    · apply mul_nonneg (Nat.cast_nonneg _); linarith
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · exact le_refl _

private lemma Noff_pos (L i : ℕ) (hi : i + 2 ≤ L) : 0 < Noff L (L - 1) i := by
  unfold Noff
  apply Real.sqrt_pos.mpr
  have hL : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hL]
  have h' : (i : ℝ) + 2 ≤ L := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- Row sum of the tridiagonal matrix `N`. -/
private lemma row_full (a : ℝ) (L k : ℕ) (j : Fin (k + 1)) :
    ∑ i, Nmat a L k j i = Ndiag a L k j.val + (if j.val < k then Noff L k j.val else 0) +
      (if 1 ≤ j.val then Noff L k (j.val - 1) else 0) := by
  have hpt : ∀ i : Fin (k + 1), Nmat a L k j i = (if j = i then Ndiag a L k j.val else 0) +
      (if i.val = j.val + 1 then Noff L k j.val else 0) +
      (if i.val + 1 = j.val then Noff L k i.val else 0) := by
    intro i
    unfold Nmat
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg h, zero_add]
      by_cases h1 : i.val = j.val + 1
      · have h2 : ¬ (i.val + 1 = j.val) := by omega
        rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
      · rw [if_neg h1, if_neg h1, zero_add]
        by_cases h2 : j.val = i.val + 1
        · rw [if_pos h2, if_pos h2.symm]
        · have h3 : ¬ (i.val + 1 = j.val) := fun h => h2 h.symm
          rw [if_neg h2, if_neg h3]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum1 : ∑ i : Fin (k + 1), (if i.val = j.val + 1 then Noff L k j.val else 0) =
      if j.val < k then Noff L k j.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if m = j.val + 1 then Noff L k j.val else 0) (k + 1)]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    by_cases h : j.val < k
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  have hsum2 : ∑ i : Fin (k + 1), (if i.val + 1 = j.val then Noff L k i.val else 0) =
      if 1 ≤ j.val then Noff L k (j.val - 1) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if m + 1 = j.val then Noff L k m else 0) (k + 1)]
    have hcongr : ∀ m ∈ Finset.range (k + 1),
        (if m + 1 = j.val then Noff L k m else 0) =
          (if m = j.val - 1 then (if 1 ≤ j.val then Noff L k m else 0) else 0) := by
      intro m _
      by_cases h1 : m + 1 = j.val
      · have h2 : m = j.val - 1 := by omega
        have h3 : 1 ≤ j.val := by omega
        rw [if_pos h1, if_pos h2, if_pos h3]
      · by_cases h2 : m = j.val - 1
        · have h3 : ¬ (1 ≤ j.val) := by omega
          rw [if_neg h1, if_pos h2, if_neg h3]
        · rw [if_neg h1, if_neg h2]
    rw [Finset.sum_congr rfl hcongr]
    have hmem : j.val - 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    simp only [Finset.sum_ite_eq', hmem, if_true]
  rw [hsum1, hsum2]

private lemma sqrt_mul_le_half_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩

private lemma castLm1 (L : ℕ) (hL : 2 ≤ L) : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- AM–GM bound for `β_j` (with `k = L - 1`). -/
private lemma Bp_le (L : ℕ) (hL : 2 ≤ L) (j : ℕ) (hj : j ≤ L - 1) :
    (if j < L - 1 then Noff L (L - 1) j else 0) ≤
      ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 := by
  have hjr : (j : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : j + 1 ≤ L)
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  split_ifs with h
  · unfold Noff
    rw [castLm1 L hL]
    rw [show ((j : ℝ) + 1) * ((j : ℝ) - ((L : ℝ) - 1) + L) * (((L : ℝ) - 1) - j) * ((L : ℝ) - j)
        = (((j : ℝ) + 1) * ((L : ℝ) - 1 - j)) * (((L : ℝ) - j) * ((j : ℝ) + 1)) by ring]
    refine (sqrt_mul_le_half_add _ _ ?_ ?_).trans (le_of_eq (by ring))
    · apply mul_nonneg <;> linarith
    · apply mul_nonneg <;> linarith
  · apply div_nonneg _ (by norm_num)
    apply mul_nonneg <;> linarith

/-- AM–GM bound for `β_{j-1}` (with `k = L - 1`). -/
private lemma Bm_le (L : ℕ) (hL : 2 ≤ L) (j : ℕ) (hj : j ≤ L - 1) :
    (if 1 ≤ j then Noff L (L - 1) (j - 1) else 0) ≤
      (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 := by
  have hjr : (j : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : j + 1 ≤ L)
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  split_ifs with h
  · unfold Noff
    rw [castLm1 L hL]
    have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [hc]
    rw [show ((j : ℝ) - 1 + 1) * ((j : ℝ) - 1 - ((L : ℝ) - 1) + L) * (((L : ℝ) - 1) - ((j : ℝ) - 1)) *
        ((L : ℝ) - ((j : ℝ) - 1)) = ((j : ℝ) * ((L : ℝ) - j)) * (((L : ℝ) - j + 1) * (j : ℝ)) by ring]
    refine (sqrt_mul_le_half_add _ _ ?_ ?_).trans (le_of_eq (by ring))
    · apply mul_nonneg <;> linarith
    · apply mul_nonneg <;> linarith
  · apply div_nonneg _ (by norm_num)
    apply mul_nonneg <;> linarith

private lemma Ndiag_eq (a : ℝ) (L : ℕ) (hL : 2 ≤ L) (j : ℕ) :
    Ndiag a L (L - 1) j = a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) := by
  unfold Ndiag
  rw [castLm1 L hL]
  ring

/-- Row bound for the whole matrix: `λ₁(N) ≤ aL(L-1) + L - 1/2`. -/
private lemma row_U (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) (j : Fin (L - 1 + 1)) :
    ∑ i, Nmat a L (L - 1) j i ≤ a * ((L : ℝ) - 1) * L + (L - 1 / 2) := by
  have hj : j.val ≤ L - 1 := Nat.lt_succ_iff.mp j.isLt
  rw [row_full, Ndiag_eq a L hL]
  have h1 := Bp_le L hL j.val hj
  have h2 := Bm_le L hL j.val hj
  have hx0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hxL : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : j.val + 1 ≤ L)
  have hkey : 0 ≤ (a - 1) * (j.val : ℝ) * (2 * (L : ℝ) - 1 - 2 * j.val) :=
    mul_nonneg (mul_nonneg (by linarith) hx0) (by linarith)
  nlinarith

/-- Row bound on the hyperplane `x₀ = 0`. -/
private lemma row_R2 (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) (j : Fin (L - 1 + 1))
    (hj0 : j ≠ 0) :
    ∑ i ∈ Finset.univ.erase 0, Nmat a L (L - 1) j i ≤
      a * ((L : ℝ) - 1) * L - ((L - 1 / 2) * ((a - 3) * L - 2) + 1 / 2) / (L + 1) := by
  have hj : j.val ≤ L - 1 := Nat.lt_succ_iff.mp j.isLt
  have hj1 : 1 ≤ j.val := by
    rcases Nat.eq_zero_or_pos j.val with h | h
    · exact absurd (Fin.ext h) hj0
    · exact h
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), row_full, Ndiag_eq a L hL]
  have hj0' : Nmat a L (L - 1) j 0 = if j.val = 1 then Noff L (L - 1) 0 else 0 := by
    unfold Nmat
    rw [if_neg hj0]
    have : ¬ ((0 : Fin (L - 1 + 1)).val = j.val + 1) := by simp
    rw [if_neg this]
    simp
  rw [hj0']
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hx0 : (1 : ℝ) ≤ j.val := by exact_mod_cast hj1
  have hxL : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : j.val + 1 ≤ L)
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hL1]
  -- case analysis on the position of `j`
  rcases Nat.lt_or_ge j.val (L - 1) with hlt | hge
  · -- `j < L - 1`
    have hxL2 : (j.val : ℝ) + 2 ≤ L := by exact_mod_cast (by omega : j.val + 2 ≤ L)
    rcases Nat.eq_or_lt_of_le hj1 with h1 | h2
    · -- `j = 1`
      rw [if_pos (show 1 ≤ j.val by omega), if_pos h1.symm, ← h1,
        if_pos (show 1 < L - 1 by omega)]
      have hb := Bp_le L hL 1 (by omega)
      rw [if_pos (by omega)] at hb
      have hL3 : (3 : ℝ) ≤ L := by
        have := hxL2; rw [← h1] at this; push_cast at this; linarith
      simp only [Nat.cast_one, Nat.sub_self] at hb ⊢
      have : 0 ≤ a * ((L : ℝ) ^ 2 - 0.5 * L - 3) := by
        apply mul_nonneg (by linarith); nlinarith
      have hb' := mul_le_mul_of_nonneg_right hb hL1.le
      nlinarith
    · -- `2 ≤ j < L - 1`
      have hjne : j.val ≠ 1 := by omega
      rw [if_neg hjne, sub_zero]
      have hb1 := Bp_le L hL j.val hj
      have hb2 := Bm_le L hL j.val hj
      have hx2 : (2 : ℝ) ≤ j.val := by exact_mod_cast h2
      have hL4 : (4 : ℝ) ≤ L := by linarith
      -- `j (2L - 1 - 2j) ≥ 3L - 6`
      have hq : 3 * (L : ℝ) - 6 ≤ (j.val : ℝ) * (2 * L - 1 - 2 * j.val) := by
        have : 0 ≤ 2 * ((j.val : ℝ) - 2) * ((L : ℝ) - 2 - j.val) + ((L : ℝ) - 2 - j.val) := by
          apply add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          linarith
        nlinarith
      have hq' : (a - 1) * (3 * (L : ℝ) - 6) ≤ (a - 1) * ((j.val : ℝ) * (2 * L - 1 - 2 * j.val)) :=
        mul_le_mul_of_nonneg_left hq (by linarith)
      have hpos : 0 ≤ (a - 4) * (2 * (L : ℝ) ^ 2 - 2.5 * L - 6) := by
        apply mul_nonneg (by linarith); nlinarith
      nlinarith
  · -- `j = L - 1`
    have hjeq : j.val = L - 1 := le_antisymm hj hge
    rw [if_neg (by omega)]
    have hxeq : (j.val : ℝ) = (L : ℝ) - 1 := by rw [hjeq, castLm1 L hL]
    have hb2 := Bm_le L hL j.val hj
    have hbm : (if 1 ≤ j.val then Noff L (L - 1) (j.val - 1) else 0) -
        (if j.val = 1 then Noff L (L - 1) 0 else 0) ≤ (j.val : ℝ) * (2 * (L : ℝ) + 1 - 2 * j.val) / 2 := by
      by_cases h1 : j.val = 1
      · rw [if_pos (by omega), if_pos h1, h1, Nat.sub_self, sub_self]
        norm_num; linarith
      · rw [if_neg h1, sub_zero]; exact hb2
    rw [hxeq] at hbm
    rw [hxeq]
    have : 0 ≤ a * (0.5 * (L : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith


/-- Zero propagation along the path for a nonnegative top eigenvector. -/
private lemma pos_of_nonneg_eigvec (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L)
    (y : Fin (L - 1 + 1) → ℝ) (hy0 : ∀ i, 0 ≤ y i)
    (hy : Nmat a L (L - 1) *ᵥ y = eigDesc (Nmat a L (L - 1)) 0 • y)
    (hn : ∑ i, y i ^ 2 = 1) : ∀ i, 0 < y i := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hk : L - 1 + 1 ≤ L := by omega
  have hprop : ∀ i j, y i = 0 → 0 < Nmat a L (L - 1) i j → y j = 0 := by
    intro i j hi hij
    have h1 : (Nmat a L (L - 1) *ᵥ y) i = 0 := by rw [hy]; simp [hi]
    rw [Matrix.mulVec, dotProduct] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_nonneg (Nmat_nonneg a ha0 L (L - 1) hk i c) (hy0 c))).mp h1 j
      (Finset.mem_univ _)
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact h
  have hup : ∀ n (hn1 : n + 1 < L - 1 + 1),
      0 < Nmat a L (L - 1) ⟨n, by omega⟩ ⟨n + 1, hn1⟩ := by
    intro n hn1
    unfold Nmat
    rw [if_neg (by simp), if_pos rfl]
    exact Noff_pos L n (by omega)
  have hdown : ∀ n (hn1 : n + 1 < L - 1 + 1),
      0 < Nmat a L (L - 1) ⟨n + 1, hn1⟩ ⟨n, by omega⟩ := by
    intro n hn1
    rw [Nmat_symm]
    exact hup n hn1
  intro i
  rcases (hy0 i).lt_or_eq with h | h
  · exact h
  · exfalso
    have hdn : ∀ n (hn1 : n < L - 1 + 1), y ⟨n, hn1⟩ = 0 → y ⟨0, by omega⟩ = 0 := by
      intro n
      induction n with
      | zero => intro _ h0; exact h0
      | succ n ih =>
        intro hn1 h0
        exact ih (by omega) (hprop _ _ h0 (hdown n hn1))
    have h0 : y ⟨0, by omega⟩ = 0 := hdn i.val i.isLt (by rw [show (⟨i.val, i.isLt⟩ : Fin _) = i from rfl]; exact h.symm)
    have hall : ∀ n (hn1 : n < L - 1 + 1), y ⟨n, hn1⟩ = 0 := by
      intro n
      induction n with
      | zero => intro _; exact h0
      | succ n ih =>
        intro hn1
        exact hprop _ _ (ih (by omega)) (hup n hn1)
    have : ∑ i, y i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [show j = ⟨j.val, j.isLt⟩ from rfl, hall j.val j.isLt]
      ring
    linarith

/-- The final algebraic step of Claim 11. -/
private lemma final_alg (L lam c D θ N00 : ℝ) (hlo : N00 ≤ lam) (hhi : lam ≤ N00 + (L - 1 / 2))
    (hzq : lam - 2 * lam * c + c * N00 ≤ (N00 - D) * (1 - c)) (hDpos : 0 < D)
    (hθle : 1 - 2 * θ ≤ 0) (hkey : 0 < (L - 1 / 2) * (1 - 2 * θ) + D * (1 - θ)) : θ < c := by
  by_contra hcon
  have hcon' : c ≤ θ := not_lt.mp hcon
  have hA : lam - (N00 - D) ≤ c * (2 * lam - N00 - (N00 - D)) := by
    have hid : c * (2 * lam - N00 - (N00 - D)) - (lam - (N00 - D)) =
        (N00 - D) * (1 - c) - (lam - 2 * lam * c + c * N00) := by ring
    linarith only [hid, hzq]
  have hpos2 : 0 < 2 * lam - N00 - (N00 - D) := by linarith only [hlo, hDpos]
  have hB : c * (2 * lam - N00 - (N00 - D)) ≤ θ * (2 * lam - N00 - (N00 - D)) :=
    mul_le_mul_of_nonneg_right hcon' hpos2.le
  have hC : (lam - N00) * (1 - 2 * θ) + D * (1 - θ) ≤ 0 := by
    have hid : (lam - N00) * (1 - 2 * θ) + D * (1 - θ) =
        (lam - (N00 - D)) - θ * (2 * lam - N00 - (N00 - D)) := by ring
    rw [hid]
    linarith only [hA, hB]
  have hE : (L - 1 / 2) * (1 - 2 * θ) ≤ (lam - N00) * (1 - 2 * θ) :=
    mul_le_mul_of_nonpos_right (by linarith only [hhi]) hθle
  linarith only [hC, hE, hkey]

theorem solution (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    (∃ v : Fin (L - 1 + 1) → ℝ, Nmat a L (L - 1) *ᵥ v = eigDesc (Nmat a L (L - 1)) 0 • v ∧
        ∑ i, v i ^ 2 = 1 ∧ ∀ i, 0 < v i) ∧
      ∀ v : Fin (L - 1 + 1) → ℝ, Nmat a L (L - 1) *ᵥ v = eigDesc (Nmat a L (L - 1)) 0 • v →
        ∑ i, v i ^ 2 = 1 → (∀ i, 0 < v i) →
        Real.sqrt ((a - 2 - 1 / L) / (a - 1)) < v 0 := by
  set N := Nmat a L (L - 1) with hNdef
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hk : L - 1 + 1 ≤ L := by omega
  have hsym : ∀ i j, N i j = N j i := fun i j => Nmat_symm a L (L - 1) i j
  have hnn : ∀ i j, 0 ≤ N i j := fun i j => Nmat_nonneg a ha0 L (L - 1) hk i j
  have hherm : N.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hsym j i]
  set lam := eigDesc N 0 with hlam
  refine ⟨?_, ?_⟩
  · -- existence (Perron–Frobenius for the tridiagonal matrix)
    obtain ⟨i0, hi0⟩ := exists_eig_eq_eigDesc N hherm
    set b : Fin (L - 1 + 1) → ℝ := ⇑(hherm.eigenvectorBasis i0) with hb
    have hNb : N *ᵥ b = lam • b := by
      rw [hb, hherm.mulVec_eigenvectorBasis i0, hi0]
    have habs := abs_eigvec N hherm hnn b hNb
    refine ⟨fun i => |b i|, habs, ?_, ?_⟩
    · have hnorm : ‖hherm.eigenvectorBasis i0‖ = 1 := hherm.eigenvectorBasis.orthonormal.1 i0
      have h2 := EuclideanSpace.norm_sq_eq (hherm.eigenvectorBasis i0)
      rw [hnorm] at h2
      simp only [Real.norm_eq_abs] at h2
      rw [← hb] at h2
      simp only [sq_abs] at h2 ⊢
      linarith
    · have hn : ∑ i, (fun i => |b i|) i ^ 2 = 1 := by
        have hnorm : ‖hherm.eigenvectorBasis i0‖ = 1 := hherm.eigenvectorBasis.orthonormal.1 i0
        have h2 := EuclideanSpace.norm_sq_eq (hherm.eigenvectorBasis i0)
        rw [hnorm] at h2
        simp only [Real.norm_eq_abs] at h2
        rw [← hb] at h2
        simp only [sq_abs] at h2 ⊢
        linarith
      exact pos_of_nonneg_eigvec a ha L hL (fun i => |b i|) (fun i => abs_nonneg _) habs hn
  · intro v hv hn hpos
    have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
    -- the entry `N 0 0`
    have hN00 : N 0 0 = a * ((L : ℝ) - 1) * L := by
      rw [hNdef]
      unfold Nmat
      rw [if_pos rfl, Ndiag_eq a L hL]
      simp
      ring
    -- `λ ≥ N₀₀`
    have hlo : a * ((L : ℝ) - 1) * L ≤ lam := by
      rw [← hN00]; exact diag_le_eigDesc_zero N hherm 0
    -- `vᵀ N v = λ`
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← hn]; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ => by ring
    have hvNv : v ⬝ᵥ (N *ᵥ v) = lam := by
      rw [hv, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    -- `λ ≤ aL(L-1) + L - 1/2`
    have hhi : lam ≤ a * ((L : ℝ) - 1) * L + (L - 1 / 2) := by
      have := quad_weighted N hsym hnn Finset.univ (fun _ => 1) (fun _ _ => one_pos)
        (a * ((L : ℝ) - 1) * L + (L - 1 / 2))
        (fun i _ => by simp only [mul_one]; exact row_U a ha L hL i) v
        (fun i hi => absurd (Finset.mem_univ i) hi)
      rw [hvNv, hvv, mul_one] at this
      exact this
    -- the vector `z = v - v₀ e₀`
    set e : Fin (L - 1 + 1) → ℝ := Pi.single 0 1 with he
    set z : Fin (L - 1 + 1) → ℝ := v - v 0 • e with hz
    have hz0 : z 0 = 0 := by simp [hz, he]
    have hNv0 : (N *ᵥ v) 0 = lam * v 0 := by rw [hv]; simp
    have hev : e ⬝ᵥ (N *ᵥ v) = lam * v 0 := by
      rw [he, single_dotProduct, one_mul, hNv0]
    have hNe : N *ᵥ e = fun i => N i 0 := by
      ext i
      simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hve : v ⬝ᵥ (N *ᵥ e) = lam * v 0 := by
      rw [hNe, ← hNv0]
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym i 0]; ring
    have hee : e ⬝ᵥ (N *ᵥ e) = a * ((L : ℝ) - 1) * L := by
      rw [hNe, ← hN00, he, single_dotProduct, one_mul]
    have hve' : v ⬝ᵥ e = v 0 := by rw [he, dotProduct_single, mul_one]
    have hev' : e ⬝ᵥ v = v 0 := by rw [he, single_dotProduct, one_mul]
    have hee' : e ⬝ᵥ e = 1 := by rw [he, single_dotProduct, one_mul]; simp
    have hzz : z ⬝ᵥ z = 1 - v 0 ^ 2 := by
      rw [hz]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hvv, hve', hev', hee']
      ring
    have hzNz : z ⬝ᵥ (N *ᵥ z) = lam - 2 * lam * v 0 ^ 2 + v 0 ^ 2 * (a * ((L : ℝ) - 1) * L) := by
      rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hvNv, hve, hev, hee]
      ring
    -- the quadratic form bound on `z₀ = 0`
    set D : ℝ := (((L : ℝ) - 1 / 2) * ((a - 3) * L - 2) + 1 / 2) / (L + 1) with hD
    have hzq := quad_weighted N hsym hnn (Finset.univ.erase 0) (fun _ => 1) (fun _ _ => one_pos)
      (a * ((L : ℝ) - 1) * L - D)
      (fun i hi => by
        simp only [mul_one]
        exact row_R2 a ha L hL i (Finset.ne_of_mem_erase hi)) z
      (fun i hi => by
        have : i = 0 := by
          by_contra h
          exact hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
        rw [this]; exact hz0)
    rw [hzNz, hzz] at hzq
    -- algebra
    have hc0 : 0 < v 0 := hpos 0
    set c := v 0 ^ 2 with hc
    have hLpos : (0 : ℝ) < L := by linarith
    have hDpos : 0 < D := by
      rw [hD]
      apply div_pos _ (by linarith)
      have : 0 ≤ ((L : ℝ) - 1 / 2) * ((a - 3) * L - 2) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    set θ := (a - 2 - 1 / L) / (a - 1) with hθ
    have ha1 : a - 1 ≠ 0 := by linarith
    have hL0 : (L : ℝ) ≠ 0 := by linarith
    have hL1 : (L : ℝ) + 1 ≠ 0 := by linarith
    have hθ1 : 1 - θ = ((L : ℝ) + 1) / (L * (a - 1)) := by
      rw [hθ]; field_simp; ring
    have hθ2 : 1 - 2 * θ = -(((a - 3) * L - 2) / (L * (a - 1))) := by
      rw [hθ]; field_simp; ring
    have hθle : 1 - 2 * θ ≤ 0 := by
      rw [hθ2, neg_nonpos]
      apply div_nonneg (by nlinarith) (mul_pos hLpos (by linarith)).le
    have hkey : ((L : ℝ) - 1 / 2) * (1 - 2 * θ) + D * (1 - θ) = 1 / (2 * (L * (a - 1))) := by
      rw [hθ1, hθ2, hD]
      field_simp
      ring
    have hF : 0 < 1 / (2 * (L * (a - 1))) := by
      apply div_pos one_pos; apply mul_pos two_pos; apply mul_pos hLpos; linarith
    have hgt : θ < c := final_alg L lam c D θ (a * ((L : ℝ) - 1) * L) hlo hhi
      (by linarith only [hzq]) hDpos hθle (by rw [hkey]; exact hF)
    have hθ0 : 0 ≤ θ := by
      rw [hθ]; apply div_nonneg _ (by linarith)
      have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hLpos]; linarith only [hLr]
      linarith only [this, ha]
    calc Real.sqrt θ < Real.sqrt c := Real.sqrt_lt_sqrt hθ0 hgt
      _ = v 0 := by rw [hc, Real.sqrt_sq hc0.le]
