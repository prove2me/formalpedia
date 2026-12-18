-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:00.366484+00:00
-- url     : https://prove2.me/submissions/1667bbd5-be99-4575-a6d3-8d658831fd97

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace L46

section TS
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma topSum_set_finite (y : ι → ℝ) (j : ℕ) :
    ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = j}).Finite :=
  Set.Finite.image _ (Set.toFinite _)

lemma le_topSum (y : ι → ℝ) {j : ℕ} (s : Finset ι) (hs : s.card = j) :
    ∑ i ∈ s, y i ≤ topSum y j :=
  le_csSup (topSum_set_finite y j).bddAbove ⟨s, hs, rfl⟩

lemma topSum_set_nonempty (y : ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = j}).Nonempty := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := j)
    (by simpa using hj)
  exact ⟨_, s, hs, rfl⟩

lemma exists_topSum (y : ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = j ∧ topSum y j = ∑ i ∈ s, y i := by
  obtain ⟨s, hs, he⟩ := (topSum_set_nonempty y hj).csSup_mem (topSum_set_finite y j)
  exact ⟨s, hs, he.symm⟩

lemma topSum_le {y : ι → ℝ} {j : ℕ} (hj : j ≤ Fintype.card ι) {c : ℝ}
    (h : ∀ s : Finset ι, s.card = j → ∑ i ∈ s, y i ≤ c) : topSum y j ≤ c := by
  obtain ⟨s, hs, he⟩ := exists_topSum y hj
  rw [he]; exact h s hs

lemma topSum_perm (y : ι → ℝ) (e : ι ≃ ι) (j : ℕ) : topSum (y ∘ e) j = topSum y j := by
  unfold topSum
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.toEmbedding, by simpa using hs, ?_⟩
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.map e.symm.toEmbedding, by simpa using ht, ?_⟩
    simp

lemma topSum_card (y : ι → ℝ) : topSum y (Fintype.card ι) = ∑ i, y i := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = Fintype.card ι}) = {∑ i, y i} := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.card_eq_iff_eq_univ] at hs
      rw [hs]
    · rintro rfl
      exact ⟨Finset.univ, Finset.card_univ, rfl⟩
  rw [this, csSup_singleton]

lemma topSum_zero (y : ι → ℝ) : topSum y 0 = 0 := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = 0}) = {0} := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    constructor
    · rintro ⟨s, rfl, rfl⟩; simp
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
  rw [this, csSup_singleton]

lemma topSum_one [Nonempty ι] (y : ι → ℝ) : topSum y 1 = ⨆ i, y i := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = 1}) = Set.range y := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range, Finset.card_eq_one]
    constructor
    · rintro ⟨s, ⟨a, rfl⟩, rfl⟩; exact ⟨a, by simp⟩
    · rintro ⟨a, rfl⟩; exact ⟨{a}, ⟨a, rfl⟩, by simp⟩
  rw [this]; rfl

end TS

section Anti
variable {b : ℕ}

lemma card_filter_lt (j : ℕ) (hj : j ≤ b) :
    (Finset.univ.filter (fun i : Fin b => i.val < j)).card = j := by
  have : (Finset.univ.filter (fun i : Fin b => i.val < j)).map Fin.valEmbedding =
      Finset.range j := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

lemma sum_le_sum_of_le_card {α : Type*} [DecidableEq α] (y : α → ℝ) (A B : Finset α)
    (hc : A.card = B.card) (h : ∀ a ∈ A, ∀ c ∈ B, y a ≤ y c) :
    ∑ a ∈ A, y a ≤ ∑ c ∈ B, y c := by
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    have hB : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA hB; simp
  · have key : 0 ≤ ∑ a ∈ A, ∑ c ∈ B, (y c - y a) :=
      Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun c hc => sub_nonneg.mpr (h a ha c hc)))
    have e1 : ∑ a ∈ A, ∑ c ∈ B, (y c - y a) =
        (A.card : ℝ) * ∑ c ∈ B, y c - (B.card : ℝ) * ∑ a ∈ A, y a := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [e1, hc] at key
    have hB : (0 : ℝ) < B.card := by exact_mod_cast (hc ▸ h0)
    nlinarith

lemma sum_split {α : Type*} [DecidableEq α] (f : α → ℝ) (s t : Finset α) :
    ∑ i ∈ s, f i = ∑ i ∈ s ∩ t, f i + ∑ i ∈ s \ t, f i := by
  rw [add_comm, ← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s),
    Finset.sdiff_inter_self_left]

/-- For a decreasing vector, `topSum` is the prefix sum. -/
lemma topSum_antitone (y : Fin b → ℝ) (hy : Antitone y) (j : ℕ) (hj : j ≤ b) :
    topSum y j = ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), y i := by
  set s0 := Finset.univ.filter (fun i : Fin b => i.val < j) with hs0
  have hs0c : s0.card = j := card_filter_lt j hj
  apply le_antisymm
  · apply topSum_le (by simpa using hj)
    intro s hs
    rw [sum_split y s s0, sum_split y s0 s, Finset.inter_comm s0 s]
    apply add_le_add le_rfl
    apply sum_le_sum_of_le_card
    · have h1 := Finset.card_sdiff_add_card_inter s s0
      have h2 := Finset.card_sdiff_add_card_inter s0 s
      rw [Finset.inter_comm] at h2
      omega
    · intro a ha c hc
      simp only [Finset.mem_sdiff, hs0, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at ha hc
      apply hy
      show c ≤ a
      rw [Fin.le_def]; omega
  · exact le_topSum y s0 hs0c

end Anti

section KF
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fractional knapsack: `∑ μ_k d_k ≤ topSum μ j` for weights `0 ≤ d ≤ 1` with `∑ d = j`. -/
lemma knapsack (μ d : ι → ℝ) (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1) (j : ℕ)
    (hj : j ≤ Fintype.card ι) (hsum : ∑ k, d k = j) : ∑ k, μ k * d k ≤ topSum μ j := by
  obtain ⟨T, hT, hTe⟩ := exists_topSum μ hj
  rw [hTe]
  have hmax : ∀ s : Finset ι, s.card = j → ∑ i ∈ s, μ i ≤ ∑ i ∈ T, μ i :=
    fun s hs => hTe ▸ le_topSum μ s hs
  have hind : ∑ i ∈ T, μ i = ∑ k, μ k * (if k ∈ T then 1 else 0) := by
    simp [mul_ite, Finset.sum_ite_mem]
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · have hj0 : j = 0 := by rw [← hT, hT0, Finset.card_empty]
    have hd : ∀ k, d k = 0 := by
      intro k
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hd0 k) |>.mp
        (by rw [hsum, hj0]; simp) k (Finset.mem_univ k)
      exact h
    simp [hd, hT0]
  · obtain ⟨a0, ha0, hmin⟩ := T.exists_min_image μ hTne
    -- threshold property
    have hthr : ∀ c, c ∉ T → μ c ≤ μ a0 := by
      intro c hc
      by_contra hlt
      push_neg at hlt
      have hcard : (insert c (T.erase a0)).card = j := by
        rw [Finset.card_insert_of_notMem (fun h => hc (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem ha0, ← hT]
        have := Finset.card_pos.mpr hTne
        omega
      have h1 := hmax _ hcard
      rw [Finset.sum_insert (fun h => hc (Finset.mem_of_mem_erase h)),
        ← Finset.add_sum_erase T μ ha0] at h1
      linarith
    rw [hind]
    have key : ∀ k, μ k * d k - μ k * (if k ∈ T then 1 else 0) ≤
        μ a0 * d k - μ a0 * (if k ∈ T then 1 else 0) := by
      intro k
      by_cases hk : k ∈ T
      · simp only [hk, if_true, mul_one]
        have := hmin k hk
        nlinarith [hd1 k]
      · simp only [hk, if_false, mul_zero, sub_zero]
        have := hthr k hk
        nlinarith [hd0 k]
    have hsum2 : ∑ k, (μ a0 * d k - μ a0 * (if k ∈ T then 1 else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      simp [Finset.sum_ite_mem, hT]
    have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => key k)
    rw [hsum2, Finset.sum_sub_distrib] at this
    linarith

/-- Diagonal of a unitary conjugate in terms of eigen-weights. -/
lemma conj_diag_weights {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (V : Matrix ι ι ℂ)
    (hV1 : star V * V = 1) (hV2 : V * star V = 1) (s : Finset ι) :
    ∃ d : ι → ℝ, (∀ k, 0 ≤ d k) ∧ (∀ k, d k ≤ 1) ∧ ∑ k, d k = s.card ∧
      ∑ i ∈ s, RCLike.re ((star V * A * V) i i) = ∑ k, hA.eigenvalues k * d k := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  set W := star U * V with hW
  have hWW : star W * W = 1 := by
    rw [hW, star_mul, star_star]
    calc star V * U * (star U * V) = star V * (U * star U) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hV1]
  have hWW' : W * star W = 1 := by
    rw [hW, star_mul, star_star]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.mul_one, hUU]
  refine ⟨fun k => ∑ i ∈ s, ‖W k i‖ ^ 2, fun k => Finset.sum_nonneg (fun i _ => by positivity),
    ?_, ?_, ?_⟩
  · intro k
    have hrow : ∑ i, ‖W k i‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hWW' k) k
      simp only [mul_apply, star_apply, one_apply_eq] at h
      have h2 : ∑ i, ‖W k i‖ ^ 2 = RCLike.re (∑ i, W k i * star (W k i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have : ∑ i, W k i * star (W k i) = 1 := by
        rw [← h]
      rw [h2, this, RCLike.one_re]
    rw [← hrow]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => by positivity)
  · rw [Finset.sum_comm]
    have hcol : ∀ i, ∑ k, ‖W k i‖ ^ 2 = 1 := by
      intro i
      have h := congrFun (congrFun hWW i) i
      simp only [mul_apply, star_apply, one_apply_eq] at h
      have h2 : ∑ k, ‖W k i‖ ^ 2 = RCLike.re (∑ k, star (W k i) * W k i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have : ∑ k, star (W k i) * W k i = 1 := by rw [← h]
      rw [h2, this, RCLike.one_re]
    simp [hcol]
  · have hconj : star V * A * V = star W * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * W := by
      rw [hW, star_mul, star_star]
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    rw [hconj]
    show _ = ∑ k, hA.eigenvalues k * ∑ i ∈ s, ‖W k i‖ ^ 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_apply, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_diagonal, star_apply, Function.comp_apply,
      show star (W k i) * (RCLike.ofReal (hA.eigenvalues k) : ℂ) * W k i =
      (RCLike.ofReal (hA.eigenvalues k) : ℂ) * (star (W k i) * W k i) by ring,
      RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

section TNorm
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For Hermitian `X`, the eigenvalues of `Xᴴ X` are the squares of those of `X`. -/
lemma sqSing_multiset {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    Multiset.map (sqSing X) Finset.univ.val =
      Multiset.map (fun i => hX.eigenvalues i ^ 2) Finset.univ.val := by
  set hP := isHermitian_conjTranspose_mul_self X
  have h1 := hP.charpoly_eq
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hspec : X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hXX : Xᴴ * X = U * (diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
      diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
    rw [hX.eq]
    conv_lhs => rw [hspec]
    calc U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U *
          (U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U)
        = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * (star U * U) *
            diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ)) : ℂ)) := by
    rw [hXX, charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      charpoly_diagonal]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [sq]
  have h3 : Multiset.map (fun i => ((sqSing X i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    have e1 := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => ((sqSing X i : ℝ) : ℂ)) Finset.univ.val)
    have e2 := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val)
    rw [← e1, ← e2]
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    have k1 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((sqSing X i : ℝ) : ℂ))
        Finset.univ.val).prod = (Xᴴ * X).charpoly := by
      rw [h1]; rfl
    have k2 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((hX.eigenvalues i ^ 2 : ℝ) : ℂ))
        Finset.univ.val).prod = (Xᴴ * X).charpoly := by
      rw [h2]; rfl
    rw [k1, k2]
  have h4 := congrArg (Multiset.map Complex.re) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  exact h4

lemma traceNorm_herm {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold traceNorm
  have h := congrArg (fun s => (s.map Real.sqrt).sum) (sqSing_multiset hX)
  simp only [Multiset.map_map, Function.comp_def] at h
  have e1 : ∑ j, Real.sqrt (sqSing X j) = (Multiset.map (fun j => Real.sqrt (sqSing X j))
      Finset.univ.val).sum := rfl
  have e2 : ∑ i, |hX.eigenvalues i| = (Multiset.map (fun i => Real.sqrt (hX.eigenvalues i ^ 2))
      Finset.univ.val).sum := by
    rw [show ∑ i, |hX.eigenvalues i| = (Multiset.map (fun i => |hX.eigenvalues i|)
      Finset.univ.val).sum from rfl]
    congr 1
    refine Multiset.map_congr rfl (fun i _ => ?_)
    rw [Real.sqrt_sq_eq_abs]
  rw [e1, e2, h]

end TNorm

lemma spec_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : spec A = hA.eigenvalues := by
  unfold spec; rw [dif_pos hA]

/-- Ky Fan with a trace-norm perturbation. -/
lemma topSum_spec_le {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : ρ.trace = σ.trace) (j : ℕ) (hj : j ≤ Fintype.card ι) :
    topSum (spec σ) j ≤ topSum (spec ρ) j + traceNorm (ρ - σ) / 2 := by
  apply topSum_le hj
  intro s hs
  set V : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ) with hVdef
  have hspec : σ = V * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star V := by
    have := hσ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self hσ.eigenvectorUnitary
  have hdiag : star V * σ * V = diagonal (RCLike.ofReal ∘ hσ.eigenvalues) := by
    conv_lhs => rw [hspec]
    calc star V * (V * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star V) * V
        = (star V * V) * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * (star V * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  have hX : (ρ - σ).IsHermitian := hρ.sub hσ
  have hsplit : ∀ i, spec σ i = RCLike.re ((star V * ρ * V) i i) -
      RCLike.re ((star V * (ρ - σ) * V) i i) := by
    intro i
    rw [spec_eq hσ, ← map_sub, ← Matrix.sub_apply, Matrix.mul_sub,
      Matrix.sub_mul, sub_sub_cancel, hdiag]
    simp
  simp only [hsplit, Finset.sum_sub_distrib]
  obtain ⟨d, hd0, hd1, hdsum, hde⟩ := conj_diag_weights hρ V hV1 hV2 s
  obtain ⟨d', hd0', hd1', hdsum', hde'⟩ := conj_diag_weights hX V hV1 hV2 s
  rw [hde, hde']
  have h1 : ∑ k, hρ.eigenvalues k * d k ≤ topSum (spec ρ) j := by
    rw [spec_eq hρ]
    exact knapsack _ d hd0 hd1 j hj (by rw [hdsum, hs])
  have h2 : -(traceNorm (ρ - σ) / 2) ≤ ∑ k, hX.eigenvalues k * d' k := by
    have hpt : ∀ k, (hX.eigenvalues k - |hX.eigenvalues k|) / 2 ≤ hX.eigenvalues k * d' k := by
      intro k
      rcases le_or_gt 0 (hX.eigenvalues k) with h | h
      · rw [abs_of_nonneg h]; simp only [sub_self, zero_div]
        exact mul_nonneg h (hd0' k)
      · rw [abs_of_neg h]
        nlinarith [hd1' k, hd0' k]
    have hsum0 : ∑ k, hX.eigenvalues k = 0 := by
      have h := hX.trace_eq_sum_eigenvalues
      rw [trace_sub, htr, sub_self] at h
      have h' := congrArg Complex.re h
      simp only [Complex.zero_re, Complex.re_sum] at h'
      rw [h']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp
    have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum0, ← traceNorm_herm hX] at this
    linarith
  linarith

end KF

section Prefix
variable {b : ℕ}

lemma card_filter_ge (j : ℕ) (hj : j ≤ b) :
    (Finset.univ.filter (fun i : Fin b => ¬ i.val < j)).card = b - j := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
    (fun i : Fin b => i.val < j)
  rw [card_filter_lt j hj, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The prefix sums of `x` dominate `(j+1)/b`. -/
lemma prefix_lb (x : Fin b → ℝ) (hanti : Antitone x) (hxnn : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (hb2 : 2 ≤ b) (hxb : x ⟨b - 1, by omega⟩ = 0)
    (hx0 : 2 / (b : ℝ) ≤ x ⟨0, by omega⟩) (j : ℕ) (hj1 : 1 ≤ j) (hjb : j ≤ b - 1) :
    ((j : ℝ) + 1) ≤ b * ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), x i := by
  set S := ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), x i with hS
  set m := x ⟨j - 1, by omega⟩ with hm
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbx0 : 2 ≤ (b : ℝ) * x ⟨0, by omega⟩ := by
    rw [div_le_iff₀ hbpos] at hx0; linarith
  -- lower part
  have h0mem : (⟨0, by omega⟩ : Fin b) ∈ Finset.univ.filter (fun i : Fin b => i.val < j) := by
    simp; omega
  have hlow : x ⟨0, by omega⟩ + ((j : ℝ) - 1) * m ≤ S := by
    rw [hS, ← Finset.add_sum_erase _ _ h0mem]
    apply add_le_add le_rfl
    have hc : ((Finset.univ.filter (fun i : Fin b => i.val < j)).erase ⟨0, by omega⟩).card =
        j - 1 := by
      rw [Finset.card_erase_of_mem h0mem, card_filter_lt j (by omega)]
    have := Finset.card_nsmul_le_sum
      ((Finset.univ.filter (fun i : Fin b => i.val < j)).erase ⟨0, by omega⟩) x m (by
        intro i hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        apply hanti
        rw [Fin.le_def]; simp; omega)
    rw [hc, nsmul_eq_mul] at this
    have hj' : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1]; simp
    rw [hj'] at this
    linarith
  -- upper part
  have hlast : (⟨b - 1, by omega⟩ : Fin b) ∈ Finset.univ.filter (fun i : Fin b => ¬ i.val < j) := by
    simp; omega
  have hup : 1 - S ≤ ((b : ℝ) - 1 - j) * m := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin b))
      (fun i : Fin b => i.val < j) x
    rw [hsum] at hsplit
    have e : 1 - S = ∑ i ∈ Finset.univ.filter (fun i : Fin b => ¬ i.val < j), x i := by
      rw [hS]; linarith
    rw [e, ← Finset.add_sum_erase _ _ hlast, hxb, zero_add]
    have hc : ((Finset.univ.filter (fun i : Fin b => ¬ i.val < j)).erase ⟨b - 1, by omega⟩).card =
        b - j - 1 := by
      rw [Finset.card_erase_of_mem hlast, card_filter_ge j (by omega)]
    have := Finset.sum_le_card_nsmul
      ((Finset.univ.filter (fun i : Fin b => ¬ i.val < j)).erase ⟨b - 1, by omega⟩) x m (by
        intro i hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        apply hanti
        rw [Fin.le_def]; simp; omega)
    rw [hc, nsmul_eq_mul] at this
    have hj' : ((b - j - 1 : ℕ) : ℝ) = (b : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
    rw [hj'] at this
    exact this
  have hmnn : 0 ≤ m := hxnn _
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjb' : (j : ℝ) ≤ b - 1 := by
    have : j ≤ b - 1 := hjb
    have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h2]; exact_mod_cast this
  rcases eq_or_lt_of_le hb2 with hb | hb
  · -- b = 2, j = 1
    have hj : j = 1 := by omega
    subst hj
    have : S = x ⟨0, by omega⟩ := by
      rw [hS]
      rw [Finset.sum_eq_single_of_mem _ h0mem]
      intro i hi hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd (Fin.ext (by simp; omega)) hne
    rw [this]; push_cast; linarith
  · have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    -- `(j-1)(1-S) ≤ (b-1-j)(S - x0)`
    have key : ((j : ℝ) - 1) * (1 - S) ≤ ((b : ℝ) - 1 - j) * (S - x ⟨0, by omega⟩) := by
      have h1 : ((j : ℝ) - 1) * (1 - S) ≤ ((j : ℝ) - 1) * (((b : ℝ) - 1 - j) * m) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
      have h2 : ((b : ℝ) - 1 - j) * (((j : ℝ) - 1) * m) ≤ ((b : ℝ) - 1 - j) * (S - x ⟨0, by omega⟩) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hbx0 (show (0:ℝ) ≤ (b : ℝ) - 1 - j by linarith)]

end Prefix

section Kar

lemma abel_nonneg (c a : ℕ → ℝ) (n : ℕ) (hc : ∀ k, k + 1 < n → c (k + 1) ≤ c k)
    (hA : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, a i) (hA0 : ∑ i ∈ Finset.range n, a i = 0) :
    0 ≤ ∑ i ∈ Finset.range n, c i * a i := by
  have h := Finset.sum_range_by_parts (f := c) (g := a) (n := n)
  simp only [smul_eq_mul] at h
  rw [h, hA0, mul_zero, zero_sub, neg_nonneg]
  apply Finset.sum_nonpos
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 := hc i (by omega)
  have h2 := hA (i + 1) (by omega)
  nlinarith

lemma fin_filter_sum {b : ℕ} (k : ℕ) (hk : k ≤ b) (a : Fin b → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < k), a i =
      ∑ n ∈ Finset.range k, (if h : n < b then a ⟨n, h⟩ else 0) := by
  rw [Finset.sum_filter]
  have e : ∀ i : Fin b, (if i.val < k then a i else 0) =
      (fun n : ℕ => if n < k then (if h : n < b then a ⟨n, h⟩ else 0) else 0) i.val := by
    intro i; simp [i.isLt]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < k then (if h : n < b then a ⟨n, h⟩ else 0)
    else 0), ← Finset.sum_filter]
  congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Karamata's inequality for two decreasingly sorted vectors (via a monotone subgradient). -/
lemma karamata_sorted {b : ℕ} (y z : Fin b → ℝ)
    (hpre : ∀ j ≤ b, ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), y i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), z i)
    (htot : ∑ i, y i = ∑ i, z i) (φ g : ℝ → ℝ)
    (hsub : ∀ i, g (y i) * (z i - y i) ≤ φ (z i) - φ (y i))
    (hg : ∀ i i' : Fin b, i ≤ i' → g (y i') ≤ g (y i)) :
    ∑ i, φ (y i) ≤ ∑ i, φ (z i) := by
  have h1 : ∑ i, g (y i) * (z i - y i) ≤ ∑ i, φ (z i) - ∑ i, φ (y i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun i _ => hsub i)
  suffices h2 : 0 ≤ ∑ i, g (y i) * (z i - y i) by linarith
  set c : ℕ → ℝ := fun n => if h : n < b then g (y ⟨n, h⟩) else 0 with hc
  set a : ℕ → ℝ := fun n => if h : n < b then z ⟨n, h⟩ - y ⟨n, h⟩ else 0 with ha
  have e : ∑ i, g (y i) * (z i - y i) = ∑ n ∈ Finset.range b, c n * a n := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => c n * a n)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hc, ha, i.isLt]
  have hA : ∀ k ≤ b, ∑ n ∈ Finset.range k, a n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < k), z i -
        ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < k), y i := by
    intro k hk
    rw [← Finset.sum_sub_distrib, fin_filter_sum k hk]
  rw [e]
  apply abel_nonneg c a b
  · intro k hk
    simp only [hc, dif_pos hk, dif_pos (show k < b by omega)]
    exact hg _ _ (by rw [Fin.le_def]; simp)
  · intro k hk
    rw [hA k hk]; linarith [hpre k hk]
  · rw [hA b le_rfl]
    have : Finset.univ.filter (fun i : Fin b => i.val < b) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [this, htot, sub_self]

/-- A decreasing rearrangement. -/
lemma exists_antitone_perm {b : ℕ} (l : Fin b → ℝ) :
    ∃ e : Fin b ≃ Fin b, Antitone (l ∘ e) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort l), ?_⟩
  intro i i' hii'
  have hm := Tuple.monotone_sort l
  have : Fin.revPerm i' ≤ Fin.revPerm i := by
    simp only [Fin.revPerm_apply]; exact Fin.rev_le_rev.mpr hii'
  exact hm this

end Kar

section Ent

lemma rpow_subgrad (p : ℝ) (hp : 1 < p) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    p * y ^ (p - 1) * (z - y) ≤ z ^ p - y ^ p := by
  rcases eq_or_lt_of_le hy with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [mul_zero, zero_mul, sub_zero]
    exact Real.rpow_nonneg hz p
  · have hs : -1 ≤ z / y - 1 := by
      have : 0 ≤ z / y := div_nonneg hz hy
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hp.le
    rw [show 1 + (z / y - 1) = z / y by ring, Real.div_rpow hz hy] at hb
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos h p
    have e : y ^ p = y ^ (p - 1) * y := by
      rw [← Real.rpow_add_one h.ne']; congr 1; ring
    rw [le_div_iff₀ hyp] at hb
    have : p * y ^ (p - 1) * (z - y) = y ^ p * (p * (z / y - 1)) := by
      rw [e]; field_simp
    rw [this]
    nlinarith

lemma xlogx_subgrad (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (Real.log v + 1) * (u - v) ≤ u * Real.log u - v * Real.log v := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne', inv_div] at h
  have h2 : u * (1 - v / u) ≤ u * (Real.log u - Real.log v) := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at h2
  nlinarith

lemma negMulLog_add_le (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.negMulLog (s + t) ≤ Real.negMulLog s + Real.negMulLog t := by
  simp only [Real.negMulLog]
  have h1 : s * Real.log s ≤ s * Real.log (s + t) := by
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hs
  have h2 : t * Real.log t ≤ t * Real.log (s + t) := by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ht
  nlinarith

end Ent

end L46

open L46 in
/-- **Lemma 4.6 (Smoothed majorization)**, arXiv:2610.06533v1, pp. 18-19.
Let `ρ, σ ∈ M_b(ℂ)` be states and `x` a decreasing probability vector with `x_b = 0`,
`x₁ ≥ 2/b`, `x ≺ λ(σ)`. Suppose `(1/2)‖ρ − σ‖₁ ≤ δ < 1/b`; set `ε = bδ` and
`x_δ = (1 − ε)x + (ε/b)1_b`. Then `x_δ ≺ λ(ρ)` (72); for `1 < p < ∞`,
`H_p(ρ) ≤ H_p(x) − (p/(p − 1)) log(1 − ε)` (73); `H_∞(ρ) ≤ H_∞(x) − log(1 − ε)` (74); and
`H₁(ρ) ≤ H₁(x) + ε log b + h_b(ε)` (75). -/
theorem solution (b : ℕ) (hb0 : 0 < b) (ρ σ : Matrix (Fin b) (Fin b) ℂ)
    (hρ : IsState ρ) (hσ : IsState σ)
    (x : Fin b → ℝ) (hxanti : Antitone x) (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1)
    (hxb : x ⟨b - 1, by omega⟩ = 0) (hx1 : 2 / (b : ℝ) ≤ x ⟨0, hb0⟩)
    (hmaj : Majorized x (spec σ))
    (δ : ℝ) (hδ : traceNorm (ρ - σ) / 2 ≤ δ) (hδb : δ < 1 / (b : ℝ)) :
    let ε : ℝ := b * δ
    let xδ : Fin b → ℝ := fun i => (1 - ε) * x i + ε / b
    Majorized xδ (spec ρ) ∧
    (∀ p : ℝ, 1 < p →
        renyi (p : WithTop ℝ) ρ ≤ renyiVec (p : WithTop ℝ) x - p / (p - 1) * Real.log (1 - ε)) ∧
    renyi ⊤ ρ ≤ renyiVec ⊤ x - Real.log (1 - ε) ∧
    renyi ((1 : ℝ) : WithTop ℝ) ρ ≤
      renyiVec ((1 : ℝ) : WithTop ℝ) x + ε * Real.log b + hb ε := by
  intro ε xδ
  classical
  have hb2 : 2 ≤ b := by
    by_contra h
    have hb1 : b = 1 := by omega
    subst hb1
    have : x ⟨0, hb0⟩ = 0 := hxb
    rw [this] at hx1; norm_num at hx1
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
  have htn : 0 ≤ traceNorm (ρ - σ) := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hδ0 : 0 ≤ δ := by linarith
  have hεdef : ε = b * δ := rfl
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hε1 : ε < 1 := by
    rw [hεdef]
    calc (b : ℝ) * δ < b * (1 / b) := mul_lt_mul_of_pos_left hδb hbpos
      _ = 1 := by field_simp
  have h1ε : 0 < 1 - ε := by linarith
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  have hσh : σ.IsHermitian := hσ.1.isHermitian
  have hspec_nn : ∀ i, 0 ≤ spec ρ i := by
    intro i; rw [spec_eq hρh]; exact hρ.1.eigenvalues_nonneg i
  have hsum_spec : ∀ {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian), A.trace = 1 →
      ∑ i, spec A i = 1 := by
    intro A hA htr
    rw [spec_eq hA]
    have h := hA.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  have hρsum := hsum_spec hρh hρ.2
  have hxδ_def : ∀ i, xδ i = (1 - ε) * x i + ε / b := fun i => rfl
  have hxδ_anti : Antitone xδ := by
    intro i i' h
    simp only [hxδ_def]
    have := hxanti h
    nlinarith
  have hxδ_nn : ∀ i, 0 ≤ xδ i := by
    intro i; simp only [hxδ_def]
    have := hxnn i
    have : 0 ≤ ε / b := by positivity
    nlinarith
  have hxδ_lb : ∀ i, (1 - ε) * x i ≤ xδ i := by
    intro i; simp only [hxδ_def]
    have : 0 ≤ ε / b := by positivity
    linarith
  have hxδ_sum : ∑ i, xδ i = 1 := by
    simp only [hxδ_def, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  -- Ky Fan
  have hKF : ∀ j ≤ b, topSum (spec σ) j ≤ topSum (spec ρ) j + δ := by
    intro j hj
    have := topSum_spec_le hρh hσh (by rw [hρ.2, hσ.2]) j (by simpa using hj)
    linarith
  -- majorization (72)
  have hmajδ : Majorized xδ (spec ρ) := by
    refine ⟨fun j hj => ?_, by rw [hxδ_sum, hρsum]⟩
    rw [Fintype.card_fin] at hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [topSum_zero, topSum_zero]
    rcases eq_or_lt_of_le hj with hjb | hjb
    · subst hjb
      have e1 := topSum_card xδ
      have e2 := topSum_card (spec ρ)
      rw [Fintype.card_fin] at e1 e2
      rw [e1, e2, hxδ_sum, hρsum]
    · have hS := prefix_lb x hxanti hxnn hxsum hb2 hxb hx1 j hpos (by omega)
      rw [topSum_antitone xδ hxδ_anti j hj]
      have hx_top := topSum_antitone x hxanti j hj
      have hmajj := hmaj.1 j (by simpa using hj)
      have hKFj := hKF j hj
      have hsumδ : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), xδ i =
          (1 - ε) * ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), x i +
            j * (ε / b) := by
        simp only [hxδ_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          card_filter_lt j hj, nsmul_eq_mul]
      rw [hsumδ]
      set S := ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), x i with hSdef
      have key : (1 - ε) * S + j * (ε / b) ≤ S - δ := by
        rw [hεdef]
        have e : (j : ℝ) * ((b : ℝ) * δ / b) = j * δ := by field_simp
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left hS hδ0]
      linarith
  -- a decreasing rearrangement of `λ(ρ)`
  obtain ⟨e, he⟩ := exists_antitone_perm (spec ρ)
  set z : Fin b → ℝ := spec ρ ∘ e with hz
  have hz_nn : ∀ i, 0 ≤ z i := fun i => hspec_nn (e i)
  have hpre : ∀ j ≤ b, ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), xδ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), z i := by
    intro j hj
    rw [← topSum_antitone xδ hxδ_anti j hj, ← topSum_antitone z he j hj, hz, topSum_perm]
    exact hmajδ.1 j (by simpa using hj)
  have hperm : ∀ f : ℝ → ℝ, ∑ i, f (spec ρ i) = ∑ i, f (z i) :=
    fun f => (Equiv.sum_comp e (fun i => f (spec ρ i))).symm
  have htot : ∑ i, xδ i = ∑ i, z i := by
    have h := hperm (fun t => t)
    rw [hxδ_sum, ← h, hρsum]
  have hxpos : 0 < x ⟨0, hb0⟩ := lt_of_lt_of_le (by positivity) hx1
  refine ⟨hmajδ, ?_, ?_, ?_⟩
  · -- (73)
    intro p hp
    have hk := karamata_sorted xδ z hpre htot (fun t => t ^ p) (fun t => p * t ^ (p - 1))
      (fun i => rpow_subgrad p hp _ _ (hxδ_nn i) (hz_nn i))
      (fun i i' h => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hxδ_nn i') (hxδ_anti h) (by linarith)) (by linarith))
    have hρp : ∑ i, spec ρ i ^ p = ∑ i, z i ^ p := hperm (fun t => t ^ p)
    have hSx : 0 < ∑ i, x i ^ p :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos p)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hxnn j) p) (Finset.mem_univ _))
    have hlow : (1 - ε) ^ p * ∑ i, x i ^ p ≤ ∑ i, xδ i ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.mul_rpow h1ε.le (hxnn i)]
      exact Real.rpow_le_rpow (mul_nonneg h1ε.le (hxnn i)) (hxδ_lb i) (by linarith)
    have hSδ : 0 < ∑ i, xδ i ^ p :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos h1ε p) hSx) hlow
    have hlog1 : Real.log (∑ i, xδ i ^ p) ≤ Real.log (∑ i, spec ρ i ^ p) :=
      Real.log_le_log hSδ (by rw [hρp]; exact hk)
    have hlog2 : p * Real.log (1 - ε) + Real.log (∑ i, x i ^ p) ≤ Real.log (∑ i, xδ i ^ p) := by
      have := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos h1ε p) hSx) hlow
      rwa [Real.log_mul (Real.rpow_pos_of_pos h1ε p).ne' hSx.ne', Real.log_rpow h1ε] at this
    have hp1 : p ≠ 1 := by linarith
    show (if p = 1 then ∑ i, Real.negMulLog (spec ρ i)
        else (1 - p)⁻¹ * Real.log (∑ i, spec ρ i ^ p)) ≤
      (if p = 1 then ∑ i, Real.negMulLog (x i) else (1 - p)⁻¹ * Real.log (∑ i, x i ^ p)) -
        p / (p - 1) * Real.log (1 - ε)
    rw [if_neg hp1, if_neg hp1]
    have hneg : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have e : (1 - p)⁻¹ * (p * Real.log (1 - ε) + Real.log (∑ i, x i ^ p)) =
        (1 - p)⁻¹ * Real.log (∑ i, x i ^ p) - p / (p - 1) * Real.log (1 - ε) := by
      have h1 : (1 - p) ≠ 0 := by intro h; apply hp1; linarith
      have h2 : (p - 1) ≠ 0 := by intro h; apply hp1; linarith
      field_simp
      ring
    calc (1 - p)⁻¹ * Real.log (∑ i, spec ρ i ^ p)
        ≤ (1 - p)⁻¹ * Real.log (∑ i, xδ i ^ p) := mul_le_mul_of_nonpos_left hlog1 hneg.le
      _ ≤ (1 - p)⁻¹ * (p * Real.log (1 - ε) + Real.log (∑ i, x i ^ p)) :=
          mul_le_mul_of_nonpos_left hlog2 hneg.le
      _ = _ := e
  · -- (74)
    have hne : Nonempty (Fin b) := ⟨⟨0, hb0⟩⟩
    have hsupρ : (1 - ε) * x ⟨0, hb0⟩ ≤ ⨆ i, spec ρ i := by
      have h1 := hmajδ.1 1 (by simp; omega)
      rw [topSum_one (spec ρ), topSum_antitone xδ hxδ_anti 1 (by omega)] at h1
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < 1), xδ i = xδ ⟨0, hb0⟩ := by
        rw [Finset.sum_eq_single_of_mem (⟨0, hb0⟩ : Fin b) (by simp)]
        intro i hi hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact absurd (Fin.ext (by simp; omega)) hne
      rw [this] at h1
      linarith [hxδ_lb ⟨0, hb0⟩]
    have hsupx : (⨆ i, x i) = x ⟨0, hb0⟩ := by
      apply le_antisymm
      · exact ciSup_le (fun i => hxanti (by rw [Fin.le_def]; simp))
      · exact le_ciSup (Set.finite_range _).bddAbove _
    show -Real.log (⨆ i, spec ρ i) ≤ -Real.log (⨆ i, x i) - Real.log (1 - ε)
    rw [hsupx]
    have := Real.log_le_log (mul_pos h1ε hxpos) hsupρ
    rw [Real.log_mul h1ε.ne' hxpos.ne'] at this
    linarith
  · -- (75)
    have hkar : ∀ η : ℝ, 0 < η → ∑ i, -Real.negMulLog (xδ i + η) ≤
        ∑ i, -Real.negMulLog (z i + η) := by
      intro η hη
      apply karamata_sorted xδ z hpre htot (fun t => -Real.negMulLog (t + η))
        (fun t => Real.log (t + η) + 1)
      · intro i
        have := xlogx_subgrad (z i + η) (xδ i + η) (by linarith [hz_nn i])
          (by linarith [hxδ_nn i])
        simp only [Real.negMulLog, neg_neg, neg_mul]
        have e : z i + η - (xδ i + η) = z i - xδ i := by ring
        rw [e] at this
        linarith
      · intro i i' h
        have h1 := hxδ_anti h
        have := Real.log_le_log (by linarith [hxδ_nn i']) (by linarith : xδ i' + η ≤ xδ i + η)
        linarith
    have hlim : ∑ i, -Real.negMulLog (xδ i) ≤ ∑ i, -Real.negMulLog (z i) := by
      have hF : Continuous (fun η : ℝ => ∑ i, -Real.negMulLog (xδ i + η)) := by fun_prop
      have hG : Continuous (fun η : ℝ => ∑ i, -Real.negMulLog (z i + η)) := by fun_prop
      have h1 := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h2 := (hG.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simp only [add_zero] at h1 h2
      exact le_of_tendsto_of_tendsto h1 h2
        (eventually_nhdsWithin_of_forall (fun η hη => hkar η hη))
    have hH : ∑ i, Real.negMulLog (spec ρ i) ≤ ∑ i, Real.negMulLog (xδ i) := by
      rw [hperm Real.negMulLog]
      simp only [Finset.sum_neg_distrib] at hlim
      linarith
    have hx1' : ∀ i, x i ≤ 1 := fun i => by
      rw [← hxsum]; exact Finset.single_le_sum (fun j _ => hxnn j) (Finset.mem_univ i)
    have hH0 : 0 ≤ ∑ i, Real.negMulLog (x i) :=
      Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hxnn i) (hx1' i))
    have hpt : ∀ i, Real.negMulLog (xδ i) ≤ x i * Real.negMulLog (1 - ε) +
        (1 - ε) * Real.negMulLog (x i) +
        ((b : ℝ)⁻¹ * Real.negMulLog ε + ε * ((b : ℝ)⁻¹ * Real.log b)) := by
      intro i
      have h := negMulLog_add_le ((1 - ε) * x i) (ε / b) (mul_nonneg h1ε.le (hxnn i))
        (by positivity)
      rw [Real.negMulLog_mul, div_eq_mul_inv, Real.negMulLog_mul] at h
      have hb' : Real.negMulLog (b : ℝ)⁻¹ = (b : ℝ)⁻¹ * Real.log b := by
        simp [Real.negMulLog, Real.log_inv]
      rw [hb'] at h
      exact h
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    set c : ℝ := (b : ℝ)⁻¹ * Real.negMulLog ε + ε * ((b : ℝ)⁻¹ * Real.log b) with hc
    have hsum' : ∑ i, (x i * Real.negMulLog (1 - ε) + (1 - ε) * Real.negMulLog (x i) + c) =
        Real.negMulLog (1 - ε) + (1 - ε) * ∑ i, Real.negMulLog (x i) + b * c := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hxsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    rw [hsum'] at hsum
    have hbb : (b : ℝ) * c = Real.negMulLog ε + ε * Real.log b := by
      rw [hc]; field_simp
    rw [hbb] at hsum
    have hbin : hb ε = Real.negMulLog ε + Real.negMulLog (1 - ε) := by
      unfold hb; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub ε
    show (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec ρ i)
        else (1 - 1)⁻¹ * Real.log (∑ i, spec ρ i ^ (1 : ℝ))) ≤
      (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (x i)
        else (1 - 1)⁻¹ * Real.log (∑ i, x i ^ (1 : ℝ))) + ε * Real.log b + hb ε
    rw [if_pos rfl, if_pos rfl, hbin]
    nlinarith [mul_nonneg hε0 hH0]

