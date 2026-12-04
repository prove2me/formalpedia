-- Prove2me | solution 1 for MatrixSenseRank.Testing.equation_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:26:01.326354+00:00
-- url     : https://prove2.me/submissions/20e2fb1a-cef4-4476-ab8e-c7a515580dc5

import Mathlib
import Definitions.hex_f9.hex_ed.Def_MatrixSenseRank_Testing_Geometry

section
set_option autoImplicit false
open scoped BigOperators Matrix InnerProductSpace

namespace MatrixSenseRank.Testing.Dev.Eq4

open ProjLikeRetr.FixedRank

variable {n m : ℕ}

def ip (X Y : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

lemma ip_eq_trace (X Y : Matrix (Fin n) (Fin m) ℝ) : ip X Y = (Xᵀ * Y).trace := by
  unfold ip Matrix.trace
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]

lemma frob_eq (X : Matrix (Fin n) (Fin m) ℝ) : frobenius X = Real.sqrt (ip X X) := by
  unfold frobenius ip
  simp only [sq]

lemma ip_orth {d : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin d) ℝ)
    (h : Y * V * Vᵀ = Y) : ip (X * V) (Y * V) = ip X Y := by
  rw [ip_eq_trace, ip_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, h]

lemma ip_cs (X Y : Matrix (Fin n) (Fin m) ℝ) : ip X Y ≤ Real.sqrt (ip X X) * Real.sqrt (ip Y Y) := by
  have h : ∀ Z W : Matrix (Fin n) (Fin m) ℝ, ip Z W = ∑ p : Fin n × Fin m, Z p.1 p.2 * W p.1 p.2 :=
    fun Z W => by unfold ip; rw [Fintype.sum_prod_type]
  rw [h, h, h]
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : Fin n × Fin m => X p.1 p.2)
    (fun p => Y p.1 p.2)
  simpa only [sq] using this

/-- Weights in `[0,1]` summing to at most `k` cannot beat the `k` largest values. -/
lemma top_k (k : ℕ) (hk : k < m ∨ k = m) (lam c : Fin m → ℝ) (hmono : Antitone lam)
    (hlam : ∀ i, 0 ≤ lam i) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i ≤ k) :
    ∑ i, lam i * c i ≤ ∑ i, if i.val < k then lam i else 0 := by
  rcases hk with hk | hk
  swap
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [if_pos (hk ▸ i.isLt)]
    exact mul_le_of_le_one_right (hlam i) (h1 i)
  set t := lam ⟨k, hk⟩ with ht
  have key : ∀ i : Fin m, lam i * c i - (if i.val < k then lam i else 0)
      ≤ t * c i - (if i.val < k then t else 0) := by
    intro i
    by_cases hi : i.val < k
    · rw [if_pos hi, if_pos hi]
      have : t ≤ lam i := hmono (show i ≤ ⟨k, hk⟩ from le_of_lt hi)
      nlinarith [h1 i]
    · rw [if_neg hi, if_neg hi]
      have : lam i ≤ t := hmono (show ⟨k, hk⟩ ≤ i from le_of_not_gt hi)
      nlinarith [h0 i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hcount : (∑ i : Fin m, if i.val < k then t else 0) = t * k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
      rw [Fin.card_filter_val_lt]; omega
    rw [this, mul_comm]
  rw [hcount] at hsum
  have : t * ∑ i, c i ≤ t * k := mul_le_mul_of_nonneg_left hc (hlam _)
  linarith

/-- An isometry spanning the row space. -/
lemma exists_rowIsometry (D : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (d : ℕ) (Q : Matrix (Fin m) (Fin d) ℝ), d = D.rank ∧ Qᵀ * Q = 1 ∧ D * Q * Qᵀ = D := by
  classical
  set L := Matrix.toEuclideanLin Dᵀ with hL
  set W := LinearMap.range L with hW
  set b := stdOrthonormalBasis ℝ W with hb
  set d := Module.finrank ℝ W with hd
  set Q : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i r => (b r : EuclideanSpace ℝ (Fin m)) i
    with hQ
  have hrank : d = D.rank := by
    rw [← Matrix.rank_transpose D, hd, hW, hL]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.rank_eq_finrank_range_toLin Dᵀ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin m), ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
    intro x y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have horth : Qᵀ * Q = 1 := by
    ext r s
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    have h1 := this r s
    rw [Submodule.coe_inner, hinner] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ, Matrix.of_apply, Matrix.one_apply]
    exact h1
  refine ⟨d, Q, hrank, horth, ?_⟩
  have key : Q * Qᵀ * Dᵀ = Dᵀ := by
    ext i j
    have hmem : L (EuclideanSpace.single j 1) ∈ W := LinearMap.mem_range_self _ _
    have hrep := b.sum_repr ⟨_, hmem⟩
    have hco : ∀ i', (L (EuclideanSpace.single j (1:ℝ))) i' = Dᵀ i' j := by
      intro i'
      rw [hL, Matrix.toLpLin_apply]
      simp [Matrix.mulVec_single_one, Matrix.col]
    have := congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin m)) i) hrep
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [hco] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [b.repr_apply_apply, Submodule.coe_inner, hinner, Matrix.mul_apply, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.transpose_apply Q, hco]
    rfl
  have := congrArg Matrix.transpose key
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this

lemma isometry_weights {d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ) (h : Qᵀ * Q = 1) :
    (∀ i, ∑ r, Q i r ^ 2 ≤ 1) ∧ ∑ i, ∑ r, Q i r ^ 2 = d := by
  constructor
  · intro i
    set P := Q * Qᵀ with hP
    have hPP : P * P = P := by
      rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, h, Matrix.one_mul]
    have hsym : ∀ a b, P a b = P b a := by
      intro a b
      simp [hP, Matrix.mul_apply, mul_comm]
    have hii : P i i = ∑ r, Q i r ^ 2 := by
      simp [hP, Matrix.mul_apply, sq]
    have h2 : P i i ^ 2 ≤ P i i := by
      have h3 : (P * P) i i = ∑ a, P i a ^ 2 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [hsym a i, sq]
      rw [hPP] at h3
      conv_rhs => rw [h3]
      exact Finset.single_le_sum (f := fun a => P i a ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [← hii]
    nlinarith
  · rw [Finset.sum_comm]
    have : ∀ r, ∑ i, Q i r ^ 2 = 1 := by
      intro r
      have := congrFun (congrFun h r) r
      simpa [Matrix.mul_apply, sq] using this
    simp [this]

lemma main (n m k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ min n m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : frobenius A = 1) :
    rankDistance k A ^ 2 = 2 - 2 * Real.sqrt (1 - singularTail k A) ∧
    singularTail k A ≤ rankDistance k A ^ 2 ∧
    rankDistance k A ^ 2 ≤ 2 * singularTail k A := by
  have hkm : k ≤ m := le_trans hkn (min_le_right _ _)
  have hAA : ip A A = 1 := by
    rw [frob_eq] at hA; exact Real.sqrt_eq_one.mp hA
  set T := Matrix.toEuclideanLin A with hT
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hsymm := T.isSymmetric_adjoint_comp_self
  set lam : Fin m → ℝ := hsymm.eigenvalues hfr with hlam
  set v := hsymm.eigenvectorBasis hfr with hv
  have hinner : ∀ {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)), ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
    intro p x y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hmono : Antitone lam := hsymm.eigenvalues_antitone hfr
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => T.isPositive_adjoint_comp_self.nonneg_eigenvalues hfr i
  set V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i => v i j with hV
  have hVtV : Vᵀ * V = 1 := by
    ext a b
    have h1 := orthonormal_iff_ite.mp v.orthonormal a b
    rw [hinner] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, Matrix.of_apply, Matrix.one_apply]
    exact h1
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hVtV
  set C := A * V with hC
  have hTv : ∀ (i : Fin m) (r : Fin n), (T (v i)) r = C r i := by
    intro i r
    rw [hT, Matrix.toLpLin_apply, hC, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct, hV]
  have hCC : Cᵀ * C = Matrix.diagonal lam := by
    ext a b
    have h1 : ⟪T (v a), T (v b)⟫_ℝ = ⟪v a, (LinearMap.adjoint T ∘ₗ T) (v b)⟫_ℝ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rw [hsymm.apply_eigenvectorBasis, inner_smul_right,
      orthonormal_iff_ite.mp (hsymm.eigenvectorBasis hfr).orthonormal a b, hinner] at h1
    simp only [hTv] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [h1, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp [hlam]
    · simp
  have hCip : ip C C = 1 := by
    rw [hC, ip_orth A A V (by rw [Matrix.mul_assoc, hVVt, Matrix.mul_one]), hAA]
  have hsumlam : ∑ i, lam i = 1 := by
    rw [← hCip, ip_eq_trace, hCC, Matrix.trace_diagonal]
  -- singular values
  have hsv : ∀ i (hi : i < m), (sv A (i+1)) ^ 2 = lam ⟨i, hi⟩ := by
    intro i hi
    unfold sv
    rw [Nat.add_sub_cancel]
    exact T.sq_singularValues_of_lt hfr hi
  have hsv0 : ∀ i, n ≤ i → sv A (i+1) = 0 := by
    intro i hi
    unfold sv
    rw [Nat.add_sub_cancel]
    refine T.singularValues_eq_zero_iff_le_finrank_range.mpr ?_
    exact le_trans (Submodule.finrank_le _) (le_trans (le_of_eq finrank_euclideanSpace_fin) hi)
  set s : ℝ := ∑ i : Fin m, if i.val < k then lam i else 0 with hs
  have htail : singularTail k A = 1 - s := by
    have h1 : singularTail k A = ∑ i ∈ Finset.range m, if k ≤ i then (sv A (i+1)) ^ 2 else 0 := by
      unfold singularTail
      refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun i hi hni => ?_
      have : n ≤ i := by
        simp only [Finset.mem_range] at hi hni
        omega
      rw [hsv0 i this]; simp
    rw [h1, Finset.sum_range, ← hsumlam, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsv i.val i.isLt]
    by_cases h : i.val < k
    · rw [if_neg (not_le.mpr h), if_pos h, sub_self]
    · rw [if_pos (not_lt.mp h), if_neg h, sub_zero]
  have hs0 : 0 < s := by
    have h0m : 0 < m := lt_of_lt_of_le hk hkm
    have hpos : 0 < lam ⟨0, h0m⟩ := by
      by_contra hc
      have : ∑ i, lam i ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => ?_
        exact le_trans (hmono (show (⟨0, h0m⟩ : Fin m) ≤ i from Nat.zero_le _)) (not_lt.mp hc)
      rw [hsumlam] at this; linarith
    refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨0, h0m⟩, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact hlam0 i
      · exact le_rfl
    · rw [if_pos (show (0:ℕ) < k by omega)]; exact hpos
  have hs1 : s ≤ 1 := by
    rw [← hsumlam]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hlam0 i
  have hdiff : ∀ B : Matrix (Fin n) (Fin m) ℝ, ip B B = 1 →
      frobenius (A - B) = Real.sqrt (2 - 2 * ip A B) := by
    intro B hB
    rw [frob_eq]
    congr 1
    have : ip (A - B) (A - B) = ip A A + ip B B - 2 * ip A B := by
      unfold ip
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply]; ring
    rw [this, hAA, hB]; ring
  -- upper bound on the inner product
  have hub : ∀ B ∈ unitRankSet n m k, ip A B ≤ Real.sqrt s := by
    rintro B ⟨hBr, hBf⟩
    have hBB : ip B B = 1 := by rw [frob_eq] at hBf; exact Real.sqrt_eq_one.mp hBf
    have hBr' : B.rank ≤ k := hBr
    set D := B * V with hD
    have hDV : B * V * Vᵀ = B := by rw [Matrix.mul_assoc, hVVt, Matrix.mul_one]
    have h1 : ip C D = ip A B := ip_orth A B V hDV
    have h2 : ip D D = 1 := by rw [hD, ip_orth B B V hDV, hBB]
    have hDr : D.rank ≤ k := le_trans (Matrix.rank_mul_le_left _ _) hBr'
    obtain ⟨d, Q, hd, hQ, hDQ⟩ := exists_rowIsometry D
    obtain ⟨hw1, hw2⟩ := isometry_weights Q hQ
    have h3 : ip (C * Q) (D * Q) = ip C D := ip_orth C D Q hDQ
    have h4 : ip (D * Q) (D * Q) = 1 := by rw [ip_orth D D Q hDQ, h2]
    have h5 : ip (C * Q) (C * Q) = ∑ i, lam i * ∑ r, Q i r ^ 2 := by
      have e : (C * Q)ᵀ * (C * Q) = Qᵀ * (Matrix.diagonal lam * Q) := by
        rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
      rw [ip_eq_trace, e]
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply (M := Qᵀ), Matrix.diagonal_mul,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h6 : ip (C * Q) (C * Q) ≤ s := by
      rw [h5, hs]
      refine top_k k (lt_or_eq_of_le hkm) lam _ hmono hlam0
        (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) hw1 ?_
      rw [hw2]; exact_mod_cast hd ▸ hDr
    calc ip A B = ip (C * Q) (D * Q) := by rw [h3, h1]
      _ ≤ Real.sqrt (ip (C * Q) (C * Q)) * Real.sqrt (ip (D * Q) (D * Q)) := ip_cs _ _
      _ ≤ Real.sqrt s := by
          rw [h4, Real.sqrt_one, mul_one]; exact Real.sqrt_le_sqrt h6
  -- attained
  have hatt : ∃ B ∈ unitRankSet n m k, ip A B = Real.sqrt s := by
    set J : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i r => if i = Fin.castLE hkm r then 1 else 0
      with hJ
    set Q : Matrix (Fin m) (Fin k) ℝ := V * J with hQdef
    have hJJ : Jᵀ * J = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hJ, Matrix.of_apply, Matrix.one_apply]
      simp [Finset.sum_ite_eq', Fin.castLE_inj, eq_comm]
    have hQQ : Qᵀ * Q = 1 := by
      rw [hQdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hVtV,
        Matrix.one_mul, hJJ]
    set Y := A * Q * Qᵀ with hY
    have hYQ : Y * Q * Qᵀ = Y := by
      have : Y * Q = A * Q := by
        rw [hY, Matrix.mul_assoc (A * Q), hQQ, Matrix.mul_one]
      rw [this]
    have hAQ : A * Q = C * J := by rw [hQdef, hC, Matrix.mul_assoc]
    have hYQ' : Y * Q = A * Q := by rw [hY, Matrix.mul_assoc (A * Q), hQQ, Matrix.mul_one]
    have hAQs : ip (A * Q) (A * Q) = s := by
      have e : (C * J)ᵀ * (C * J) = Jᵀ * (Matrix.diagonal lam * J) := by
        rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
      rw [hAQ, ip_eq_trace, e]
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply (M := Jᵀ), Matrix.diagonal_mul,
        Matrix.transpose_apply]
      rw [Finset.sum_comm, hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ r : Fin k, J i r * (lam i * J i r) = if i = Fin.castLE hkm r then lam i else 0 := by
        intro r
        simp only [hJ, Matrix.of_apply]
        split_ifs <;> simp
      simp only [this]
      by_cases hi : i.val < k
      · rw [if_pos hi]
        have : ∀ r : Fin k, (i = Fin.castLE hkm r) ↔ (r = ⟨i.val, hi⟩) := by
          intro r
          constructor
          · intro h; apply Fin.ext; simp [h]
          · intro h; apply Fin.ext; simp [h]
        simp [this]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun r _ => if_neg fun h => hi ?_
        rw [h]; simp
    have hAY : ip A Y = s := by
      rw [← ip_orth A Y Q hYQ, hYQ', hAQs]
    have hYY : ip Y Y = s := by
      rw [← ip_orth Y Y Q hYQ, hYQ', hAQs]
    set c : ℝ := (Real.sqrt s)⁻¹ with hc
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    have hsm : ∀ Z : Matrix (Fin n) (Fin m) ℝ, ip Z (c • Y) = c * ip Z Y := by
      intro Z; unfold ip
      simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsm2 : ip (c • Y) (c • Y) = c * c * ip Y Y := by
      unfold ip
      simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨c • Y, ⟨?_, ?_⟩, ?_⟩
    · show (c • Y).rank ≤ k
      have : c • Y = (c • (A * Q)) * Qᵀ := by rw [hY, Matrix.smul_mul]
      rw [this]
      exact le_trans (Matrix.rank_mul_le_left _ _)
        (le_trans (Matrix.rank_le_card_width _) (by simp))
    · rw [frob_eq, Real.sqrt_eq_one, hsm2, hYY, hc]
      field_simp
      rw [sq, hsq]
    · rw [hsm, hAY, hc]
      field_simp
      rw [sq, hsq]
  have hdist : rankDistance k A = Real.sqrt (2 - 2 * Real.sqrt s) := by
    obtain ⟨B0, hB0, hip⟩ := hatt
    have hunit : ∀ B ∈ unitRankSet n m k, ip B B = 1 := by
      intro B hB
      have := hB.2; rw [frob_eq] at this; exact Real.sqrt_eq_one.mp this
    refine IsLeast.csInf_eq ⟨⟨B0, hB0, ?_⟩, ?_⟩
    · show frobenius (A - B0) = _
      rw [hdiff B0 (hunit B0 hB0), hip]
    · rintro _ ⟨B, hB, rfl⟩
      show _ ≤ frobenius (A - B)
      rw [hdiff B (hunit B hB)]
      exact Real.sqrt_le_sqrt (by linarith [hub B hB])
  have hr1 : Real.sqrt s ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
  have hr0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have hd2 : rankDistance k A ^ 2 = 2 - 2 * Real.sqrt s := by
    rw [hdist, Real.sq_sqrt (by linarith)]
  have h1s : (1:ℝ) - (1 - s) = s := by ring
  refine ⟨by rw [hd2, htail, h1s], ?_, ?_⟩
  · rw [hd2, htail]; nlinarith [sq_nonneg (1 - Real.sqrt s)]
  · rw [hd2, htail]; nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]

end MatrixSenseRank.Testing.Dev.Eq4

namespace MatrixSenseRank.Testing

theorem chk_equation_4 (n m k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ min n m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : frobenius A = 1) :
    rankDistance k A ^ 2 = 2 - 2 * Real.sqrt (1 - singularTail k A) ∧
    singularTail k A ≤ rankDistance k A ^ 2 ∧
    rankDistance k A ^ 2 ≤ 2 * singularTail k A :=
  Dev.Eq4.main n m k hk hkn A hA

end MatrixSenseRank.Testing

end

theorem solution : type_of% @MatrixSenseRank.Testing.chk_equation_4 := @MatrixSenseRank.Testing.chk_equation_4
