-- Prove2me | solution 1 for EPRPhase.claim_10_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:55:15.426426+00:00
-- url     : https://prove2.me/submissions/3ce0284a-9203-4b40-ad26-6a695ee37733

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph
import Theorems.hex_5e.hex_1a.Thm_EPRPhase_claim_6_lemma_9

open Matrix

open EPRPhase

/-- If the quadratic form of a symmetric real matrix is bounded by `R` on the hyperplane
`x v₀ = 0`, then its second largest eigenvalue is at most `R` (Courant–Fischer). -/
lemma eigDesc_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (v₀ : ι) (R : ℝ) (hR : 0 ≤ R)
    (hC : ∀ x : ι → ℝ, x v₀ = 0 → x ⬝ᵥ (A *ᵥ x) ≤ R * (x ⬝ᵥ x)) :
    eigDesc A 1 ≤ R := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    apply Multiset.map_congr rfl
    intro x _
    simp
  rw [hre] at hsort
  by_cases hcard : 1 < Fintype.card ι
  · have h0c : 0 < Fintype.card ι := by omega
    have h1 : eigDesc A 1 = hA.eigenvalues₀ ⟨1, hcard⟩ := by
      unfold eigDesc
      rw [hsort]
      simp [List.getD_eq_getElem?_getD, hcard]
    rw [h1]
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) with he
    set i0 : ι := e ⟨0, h0c⟩ with hi0
    set i1 : ι := e ⟨1, hcard⟩ with hi1
    have hl0 : hA.eigenvalues i0 = hA.eigenvalues₀ ⟨0, h0c⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, hi0, he]
    have hl1 : hA.eigenvalues i1 = hA.eigenvalues₀ ⟨1, hcard⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, hi1, he]
    have hle : hA.eigenvalues₀ ⟨1, hcard⟩ ≤ hA.eigenvalues₀ ⟨0, h0c⟩ :=
      hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hne : i0 ≠ i1 := by
      intro h
      have := e.injective h
      simp at this
    set b0 : ι → ℝ := ⇑(hA.eigenvectorBasis i0) with hb0
    set b1 : ι → ℝ := ⇑(hA.eigenvectorBasis i1) with hb1
    have hon := hA.eigenvectorBasis.orthonormal
    have hdot : ∀ i j, (⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis j) =
        if i = j then 1 else 0 := by
      intro i j
      have := (orthonormal_iff_ite.mp hon) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      simpa [dotProduct_comm] using this
    have h00 : b0 ⬝ᵥ b0 = 1 := by simpa using hdot i0 i0
    have h11 : b1 ⬝ᵥ b1 = 1 := by simpa using hdot i1 i1
    have h01 : b0 ⬝ᵥ b1 = 0 := by simpa [hne] using hdot i0 i1
    have h10 : b1 ⬝ᵥ b0 = 0 := by rw [dotProduct_comm]; exact h01
    have hAb0 : A *ᵥ b0 = hA.eigenvalues i0 • b0 := hA.mulVec_eigenvectorBasis i0
    have hAb1 : A *ᵥ b1 = hA.eigenvalues i1 • b1 := hA.mulVec_eigenvectorBasis i1
    set l0 := hA.eigenvalues i0
    set l1 := hA.eigenvalues i1
    rw [← hl1]
    rw [← hl0, ← hl1] at hle
    by_cases hz : b1 v₀ = 0 ∧ b0 v₀ = 0
    · -- use b0
      have := hC b0 hz.2
      rw [hAb0, dotProduct_smul, smul_eq_mul, h00] at this
      linarith
    · set α := b1 v₀
      set β := b0 v₀
      set x : ι → ℝ := α • b0 - β • b1 with hx
      have hxv : x v₀ = 0 := by
        simp [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, β]; ring
      have hAx : A *ᵥ x = (α * l0) • b0 - (β * l1) • b1 := by
        rw [hx, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAb0, hAb1, smul_smul,
          smul_smul]
      have hq : x ⬝ᵥ (A *ᵥ x) = α ^ 2 * l0 + β ^ 2 * l1 := by
        rw [hAx, hx]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          h00, h11, h01, h10]
        ring
      have hn : x ⬝ᵥ x = α ^ 2 + β ^ 2 := by
        rw [hx]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          h00, h11, h01, h10]
        ring
      have hpos : 0 < α ^ 2 + β ^ 2 := by
        rcases not_and_or.mp hz with h | h
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg β]
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg α]
      have := hC x hxv
      rw [hq, hn] at this
      nlinarith [sq_nonneg α, sq_nonneg β]
  · have h1 : eigDesc A 1 = 0 := by
      unfold eigDesc
      rw [hsort]
      simp [List.getD_eq_getElem?_getD, hcard]
    rw [h1]
    exact hR

/-- Weighted Gershgorin (Schur) bound for the quadratic form of a symmetric entrywise
nonnegative matrix on vectors supported in `S`. -/
lemma quad_weighted {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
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


/-! ## The matrix `M_{k,L}` -/

private lemma Mmat_nonneg (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (A B : TokV L k) :
    0 ≤ Mmat a L k A B := by
  unfold Mmat
  rw [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  apply add_nonneg
  · rw [smul_eq_mul]
    apply mul_nonneg ha
    rw [Matrix.diagonal_apply]
    split_ifs <;> positivity
  · split_ifs <;> norm_num

private lemma Mmat_herm (a : ℝ) (L k : ℕ) : (Mmat a L k).IsHermitian := by
  ext A B
  unfold Mmat
  simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  by_cases h : A = B
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : (tokenGraph (KLL L) k).Adj A B
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg (fun h'' => h' h''.symm)]

private lemma leftCount_le {L k : ℕ} (z : TokV L k) : leftCount z ≤ k := by
  unfold leftCount
  calc (z.1.filter fun x => x.isLeft = true).card ≤ z.1.card := Finset.card_filter_le _ _
    _ = k := z.2

/-- The vertex with all `L - 1` tokens on the right side. -/
private def vstar (L : ℕ) : TokV L (L - 1) :=
  ⟨Finset.univ.map Function.Embedding.inr, by simp⟩

private lemma leftCount_vstar (L : ℕ) : leftCount (vstar L) = 0 := by
  unfold leftCount vstar
  simp

private lemma eq_vstar {L : ℕ} (z : TokV L (L - 1)) (hz : leftCount z = 0) : z = vstar L := by
  unfold leftCount at hz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  apply Subtype.ext
  have hsub : z.1 ⊆ Finset.univ.map Function.Embedding.inr := by
    intro x hx
    have := hz hx
    cases x with
    | inl l => simp at this
    | inr r => simp
  apply Finset.eq_of_subset_of_card_le hsub
  rw [z.2]
  simp

open Classical in
/-- Row sums of `M_{k,L}` against a weight depending only on the left count, restricted to the
vertices with at least one left token. -/
lemma row_sum (a : ℝ) (L k j : ℕ) (hL : 2 ≤ L) (hk : k ≤ L - 1) (hj1 : 1 ≤ j) (hj : j ≤ k)
    (f : ℕ → ℝ) (z : TokV L k) (hz : leftCount z = j) :
    ∑ z' ∈ Finset.univ.filter (fun w : TokV L k => leftCount w ≠ 0), Mmat a L k z z' * f (leftCount z') =
      a * (((k - j) * (L - j) + j * (L - 1 - (k - j)) : ℕ) : ℝ) * f j +
        (((k - j) * (L - j) : ℕ) : ℝ) * f (j + 1) +
        (if 2 ≤ j then ((j * (L - 1 - (k - j)) : ℕ) : ℝ) * f (j - 1) else 0) := by
  obtain ⟨hNp, hNm, hdeg⟩ := claim_6_lemma_9 L k j hL hk hj z hz
  set G := tokenGraph (KLL L) k
  set S := Finset.univ.filter (fun w : TokV L k => leftCount w ≠ 0) with hS
  set Np := (G.neighborFinset z).filter (fun w => leftCount w = j + 1) with hNpdef
  set Nm := (G.neighborFinset z).filter (fun w => leftCount w + 1 = j) with hNmdef
  have hzS : z ∈ S := by simp [hS, hz]; omega
  -- expand the matrix
  have hexp : ∀ z', Mmat a L k z z' * f (leftCount z') =
      (if z = z' then a * (G.degree z : ℝ) * f (leftCount z') else 0) +
        (if G.Adj z z' then f (leftCount z') else 0) := by
    intro z'
    unfold Mmat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
    split_ifs with h1 h2 h2 <;> simp_all [G]
  rw [Finset.sum_congr rfl fun z' _ => hexp z', Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos hzS, ← Finset.sum_filter]
  -- neighbours are split by the left count
  have hsub : Np ∪ Nm ⊆ G.neighborFinset z := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hdisj : Disjoint Np Nm := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Np ∪ Nm = G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree, hdeg]
    rw [hNpdef, hNmdef, hNp, hNm]
  have hfilt : S.filter (fun z' => G.Adj z z') = (Np ∪ Nm).filter (fun w => leftCount w ≠ 0) := by
    rw [hunion]
    ext w
    simp [hS, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilt, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hP : ∑ w ∈ Np.filter (fun w => leftCount w ≠ 0), f (leftCount w) =
      (((k - j) * (L - j) : ℕ) : ℝ) * f (j + 1) := by
    have h1 : Np.filter (fun w => leftCount w ≠ 0) = Np := by
      apply Finset.filter_true_of_mem
      intro w hw
      have := (Finset.mem_filter.mp hw).2
      omega
    rw [h1, Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2],
      Finset.sum_const, nsmul_eq_mul, hNp]
  have hM : ∑ w ∈ Nm.filter (fun w => leftCount w ≠ 0), f (leftCount w) =
      (if 2 ≤ j then ((j * (L - 1 - (k - j)) : ℕ) : ℝ) * f (j - 1) else 0) := by
    split_ifs with h2
    · have h1 : Nm.filter (fun w => leftCount w ≠ 0) = Nm := by
        apply Finset.filter_true_of_mem
        intro w hw
        have := (Finset.mem_filter.mp hw).2
        omega
      rw [h1, Finset.sum_congr rfl fun w hw => by
        rw [show leftCount w = j - 1 by have := (Finset.mem_filter.mp hw).2; omega],
        Finset.sum_const, nsmul_eq_mul, hNm]
    · have h1 : Nm.filter (fun w => leftCount w ≠ 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro w hw
        have := (Finset.mem_filter.mp hw).2
        omega
      rw [h1, Finset.sum_empty]
  rw [hP, hM, hdeg, hz]
  ring

/-- Ratio of consecutive weights. -/
private noncomputable def rr (L : ℕ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * i) / (2 * ((L : ℝ) - 1 - i) * ((L : ℝ) - i))

/-- The weight of the part `C_j`. -/
private noncomputable def ff (L : ℕ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, rr L i

private lemma rr_pos (L i : ℕ) (h : i + 2 ≤ L) : 0 < rr L i := by
  have h' : (i : ℝ) + 2 ≤ L := by exact_mod_cast h
  unfold rr
  apply div_pos
  · apply mul_pos <;> linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

private lemma ff_pos (L j : ℕ) (h : j + 1 ≤ L) : 0 < ff L j := by
  unfold ff
  apply Finset.prod_pos
  intro i hi
  have := Finset.mem_range.mp hi
  exact rr_pos L i (by omega)

private lemma ff_succ (L j : ℕ) : ff L (j + 1) = ff L j * rr L j := by
  unfold ff
  rw [Finset.prod_range_succ]

/-- The Gershgorin-type row bound `g(j)` is at most `R` on `1 ≤ j ≤ L − 1`. -/
private lemma g_le (a : ℝ) (ha : 4 ≤ a) (L j : ℕ) (hL : 2 ≤ L) (hj1 : 1 ≤ j) (hj : j + 1 ≤ L) :
    a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) +
        ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 +
        (if 2 ≤ j then (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 else 0) ≤
      a * L * ((L : ℝ) - 1) - min ((4 * a - 5) * L - 10 * a + 21 / 2)
        (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L)) := by
  have hT1 := min_le_left ((4 * a - 5) * L - 10 * a + 21 / 2)
    (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
  have hm := min_le_right ((4 * a - 5) * L - 10 * a + 21 / 2)
    (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
  have hT2 := le_trans hm (min_le_left ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
  have hT3 := le_trans hm (min_le_right ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
  set m := min ((4 * a - 5) * L - 10 * a + 21 / 2)
    (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hjr : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  split_ifs with h2
  · have h2r : (2 : ℝ) ≤ j := by exact_mod_cast h2
    -- convex quadratic in `j`, compare with the endpoints `2` and `L - 1`
    have hid : a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) +
        ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 + (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 =
        2 * (a - 1) * j ^ 2 - (a - 1) * (2 * L - 1) * j + a * L * (L - 1) + L - 1 / 2 := by ring
    rw [hid]
    have hg2 : 2 * (a - 1) * 2 ^ 2 - (a - 1) * (2 * L - 1) * 2 + a * L * (L - 1) + L - 1 / 2 =
        a * L * (L - 1) - ((4 * a - 5) * L - 10 * a + 21 / 2) := by ring
    have hgL : 2 * (a - 1) * (L - 1) ^ 2 - (a - 1) * (2 * L - 1) * (L - 1) + a * L * (L - 1) + L -
        1 / 2 = a * L * (L - 1) - ((a - 2) * L - a + 3 / 2) := by ring
    -- (L - 3) g(j) = (L - 1 - j) g(2) + (j - 2) g(L - 1) - 2(a-1)(j-2)(L-1-j)(L-3)
    have hconv : ((L : ℝ) - 3) * (2 * (a - 1) * j ^ 2 - (a - 1) * (2 * L - 1) * j +
        a * L * (L - 1) + L - 1 / 2) =
        ((L : ℝ) - 1 - j) * (a * L * (L - 1) - ((4 * a - 5) * L - 10 * a + 21 / 2)) +
        ((j : ℝ) - 2) * (a * L * (L - 1) - ((a - 2) * L - a + 3 / 2)) -
        2 * (a - 1) * ((j : ℝ) - 2) * ((L : ℝ) - 1 - j) * ((L : ℝ) - 3) := by ring
    have hnn : 0 ≤ 2 * (a - 1) * ((j : ℝ) - 2) * ((L : ℝ) - 1 - j) * ((L : ℝ) - 3) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith
    rcases eq_or_lt_of_le (show (3 : ℝ) ≤ L by linarith) with hL3 | hL3
    · -- L = 3, j = 2
      have hj2 : (j : ℝ) = 2 := by linarith
      rw [hj2, ← hL3]
      rw [← hL3] at hT1
      nlinarith
    · have h1 : ((L : ℝ) - 3) * (2 * (a - 1) * j ^ 2 - (a - 1) * (2 * L - 1) * j +
          a * L * (L - 1) + L - 1 / 2) ≤ ((L : ℝ) - 3) * (a * L * (L - 1) - m) := by
        rw [hconv]
        have e1 : ((L : ℝ) - 1 - j) * (a * L * (L - 1) - ((4 * a - 5) * L - 10 * a + 21 / 2)) ≤
            ((L : ℝ) - 1 - j) * (a * L * (L - 1) - m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e2 : ((j : ℝ) - 2) * (a * L * (L - 1) - ((a - 2) * L - a + 3 / 2)) ≤
            ((j : ℝ) - 2) * (a * L * (L - 1) - m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
      exact le_of_mul_le_mul_left h1 (by linarith)
  · -- j = 1
    have hj1' : (j : ℝ) = 1 := by
      have : j = 1 := by omega
      rw [this]; norm_num
    rw [hj1']
    nlinarith

/-- The weighted row inequality for a vertex with `j ≥ 1` left tokens. -/
private lemma row_ineq (a : ℝ) (ha : 4 ≤ a) (L j : ℕ) (hL : 2 ≤ L) (hj1 : 1 ≤ j) (hj : j + 1 ≤ L) :
    a * ((((L - 1 - j) * (L - j) + j * (L - 1 - (L - 1 - j)) : ℕ) : ℝ)) * ff L j +
        ((((L - 1 - j) * (L - j)) : ℕ) : ℝ) * ff L (j + 1) +
        (if 2 ≤ j then (((j * (L - 1 - (L - 1 - j))) : ℕ) : ℝ) * ff L (j - 1) else 0) ≤
      (a * L * ((L : ℝ) - 1) - min ((4 * a - 5) * L - 10 * a + 21 / 2)
        (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))) * ff L j := by
  have hA : L - 1 - (L - 1 - j) = j := by omega
  have hB : ((L - 1 - j : ℕ) : ℝ) = (L : ℝ) - 1 - j := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have hC : ((L - j : ℕ) : ℝ) = (L : ℝ) - j := by
    rw [Nat.cast_sub (by omega)]
  rw [hA]
  push_cast [hB, hC]
  set F := ff L j with hF
  have hFpos : 0 < F := ff_pos L j hj
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hjr : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  -- the term towards `C_{j+1}`
  have h2 : ((L : ℝ) - 1 - j) * ((L : ℝ) - j) * ff L (j + 1) ≤
      ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 * F := by
    rw [ff_succ, ← hF]
    rcases Nat.lt_or_ge (j + 1) L with hlt | hge
    · have hlt' : (j : ℝ) + 2 ≤ L := by exact_mod_cast hlt
      have : ((L : ℝ) - 1 - j) * ((L : ℝ) - j) * rr L j =
          ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 := by
        unfold rr
        have h1 : (L : ℝ) - 1 - j ≠ 0 := by linarith
        have h2 : (L : ℝ) - j ≠ 0 := by linarith
        field_simp
      rw [← this]
      ring_nf
      exact le_refl _
    · have hLj : (L : ℝ) = j + 1 := by
        have : L = j + 1 := by omega
        rw [this]; push_cast; ring
      rw [hLj]
      have : ((j : ℝ) + 1 - 1 - j) = 0 := by ring
      rw [this, zero_mul, zero_mul]
      have : 0 ≤ ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) - 1 - 2 * j) / 2 * F := by
        apply mul_nonneg _ hFpos.le
        apply div_nonneg _ (by norm_num)
        apply mul_nonneg (by linarith)
        linarith
      linarith
  -- the term towards `C_{j-1}`
  have h3 : (if 2 ≤ j then (j : ℝ) * j * ff L (j - 1) else 0) ≤
      (if 2 ≤ j then (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 else 0) * F := by
    split_ifs with hj2
    · have hjm : j - 1 + 1 = j := by omega
      have hFj : F = ff L (j - 1) * rr L (j - 1) := by
        rw [hF, ← ff_succ, hjm]
      have hpos' : 0 < ff L (j - 1) := ff_pos L (j - 1) (by omega)
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hrr : rr L (j - 1) = (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) /
          (2 * ((L : ℝ) - j) * ((L : ℝ) - j + 1)) := by
        unfold rr
        rw [hcast]
        congr 1 <;> ring
      rw [hFj, hrr]
      have hden : 0 < 2 * ((L : ℝ) - j) * ((L : ℝ) - j + 1) := by
        apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      have key : (j : ℝ) * j ≤ (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 *
          ((j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / (2 * ((L : ℝ) - j) * ((L : ℝ) - j + 1))) := by
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        have : 4 * ((L : ℝ) - j) * ((L : ℝ) - j + 1) ≤ (2 * (L : ℝ) + 1 - 2 * j) ^ 2 := by nlinarith
        have hjj : 0 ≤ (j : ℝ) * j := by positivity
        nlinarith
      calc (j : ℝ) * j * ff L (j - 1) ≤ ((j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 *
            ((j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / (2 * ((L : ℝ) - j) * ((L : ℝ) - j + 1)))) *
            ff L (j - 1) := mul_le_mul_of_nonneg_right key hpos'.le
        _ = _ := by ring
    · simp
  have hg := g_le a ha L j hL hj1 hj
  have hsplit : (if 2 ≤ j then (j : ℝ) * j * ff L (j - 1) else 0) =
      (if 2 ≤ j then ((j : ℝ) * j) * ff L (j - 1) else 0) := rfl
  calc a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) * F +
        ((L : ℝ) - 1 - j) * ((L : ℝ) - j) * ff L (j + 1) +
        (if 2 ≤ j then (j : ℝ) * j * ff L (j - 1) else 0)
      ≤ a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) * F +
        ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 * F +
        (if 2 ≤ j then (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 else 0) * F := by linarith
    _ = (a * (((L : ℝ) - 1 - j) * ((L : ℝ) - j) + (j : ℝ) * j) +
        ((j : ℝ) + 1) * (2 * (L : ℝ) - 1 - 2 * j) / 2 +
        (if 2 ≤ j then (j : ℝ) * (2 * (L : ℝ) + 1 - 2 * j) / 2 else 0)) * F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hFpos.le

theorem solution (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    eigDesc (Mmat a L (L - 1)) 1 ≤
      a * L * ((L : ℝ) - 1) - min ((4 * a - 5) * L - 10 * a + 21 / 2)
        (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L)) := by
  set R := a * L * ((L : ℝ) - 1) - min ((4 * a - 5) * L - 10 * a + 21 / 2)
    (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L)) with hRdef
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hR0 : 0 ≤ R := by
    have hT3 := le_trans (min_le_right ((4 * a - 5) * L - 10 * a + 21 / 2)
      (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L)))
      (min_le_right ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L))
    have : 0 ≤ ((L : ℝ) - 1) * ((L : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  set M := Mmat a L (L - 1) with hM
  have hherm : M.IsHermitian := Mmat_herm a L (L - 1)
  have hsym : ∀ i j, M i j = M j i := by
    intro i j
    have := hherm.apply j i
    simpa using this
  apply eigDesc_one_le M hherm (vstar L) R hR0
  intro x hx
  set S := Finset.univ.filter (fun w : TokV L (L - 1) => leftCount w ≠ 0) with hS
  apply quad_weighted M hsym (Mmat_nonneg a ha0 L (L - 1)) S (fun z => ff L (leftCount z))
  · intro i _
    exact ff_pos L (leftCount i) (by have := leftCount_le i; omega)
  · intro i hi
    have hi0 : leftCount i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hle := leftCount_le i
    rw [row_sum a L (L - 1) (leftCount i) hL le_rfl (by omega) hle (ff L) i rfl]
    exact row_ineq a ha L (leftCount i) hL (by omega) (by omega)
  · intro i hi
    have : leftCount i = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [eq_vstar i this]
    exact hx
