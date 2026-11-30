-- Prove2me | solution 1 for ZLIPPadding.Padding.hidden_signed_permutations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:29:37.142443+00:00
-- url     : https://prove2.me/submissions/2a0bb871-05f4-4e21-a642-a5ca629c7594

import Definitions.hex_fb.hex_7b.Def_ZLIPPadding_Padding_GramModel

namespace ZLIPPadding.Padding.F2L

open Matrix

def IsSigned {n : ℕ} (P : RMat n) (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) : Prop :=
  ∀ i j, P i j = if j = p i then (if s i then -1 else 1) else 0

lemma signed_transpose {n : ℕ} {P : RMat n} {p : Equiv.Perm (Fin n)} {s : Fin n → Bool}
    (h : IsSigned P p s) : IsSigned P.transpose p.symm (s ∘ p.symm) := by
  intro j i
  rw [transpose_apply, h i j]
  by_cases hij : i = p.symm j
  · subst hij; simp
  · have : j ≠ p i := fun hj => hij (by rw [hj]; simp)
    rw [if_neg this, if_neg hij]

lemma signed_int {n : ℕ} {P : RMat n} {p : Equiv.Perm (Fin n)} {s : Fin n → Bool}
    (h : IsSigned P p s) (z : ZVec n) :
    ∃ w : ZVec n, P.mulVec (fun j => (z j : ℝ)) = fun i => (w i : ℝ) := by
  refine ⟨fun i => (if s i then -1 else 1) * z (p i), ?_⟩
  funext i
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (p i)]
  · rw [h i (p i), if_pos rfl]; split_ifs <;> push_cast <;> ring
  · intro j _ hj; rw [h i j, if_neg hj, zero_mul]
  · simp

lemma signed_orth {n : ℕ} {P : RMat n} {p : Equiv.Perm (Fin n)} {s : Fin n → Bool}
    (h : IsSigned P p s) : P.transpose * P = 1 := by
  ext j k
  rw [mul_apply, Finset.sum_eq_single (p.symm j)]
  · have hpi : p (p.symm j) = j := by simp
    rw [transpose_apply, h (p.symm j) j, h (p.symm j) k, hpi, if_pos rfl, one_apply]
    by_cases hjk : k = j
    · subst hjk; rw [if_pos rfl, if_pos rfl]; split_ifs <;> norm_num
    · rw [if_neg hjk, if_neg (Ne.symm hjk), mul_zero]
  · intro i _ hi
    rw [transpose_apply, h i j, if_neg, zero_mul]
    intro hj; exact hi (by rw [hj]; simp)
  · simp

lemma image_sub {n : ℕ} {O P : RMat n} (hO : Orthogonal O) {p : Equiv.Perm (Fin n)}
    {s : Fin n → Bool} (h : IsSigned P p s) :
    (O * P * O.transpose).mulVec '' integerLattice O ⊆ integerLattice O := by
  rintro _ ⟨x, ⟨z, rfl⟩, rfl⟩
  obtain ⟨w, hw⟩ := signed_int h z
  refine ⟨w, ?_⟩
  rw [mulVec_mulVec, show O * P * O.transpose * O = O * P by
    rw [mul_assoc, hO, mul_one], ← mulVec_mulVec, hw]

lemma unit_int_vec {n : ℕ} (v : Fin n → ℤ) (hv : ∑ i, v i ^ 2 = 1) :
    ∃ i, (v i = 1 ∨ v i = -1) ∧ ∀ j, j ≠ i → v j = 0 := by
  have : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hv
  obtain ⟨i, hi⟩ := this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hv
  have h1 : 1 ≤ v i ^ 2 := by
    have := Int.one_le_abs hi; nlinarith [sq_abs (v i)]
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsq : v i ^ 2 = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase i, v j ^ 2 = 0 := by omega
  refine ⟨i, ?_, ?_⟩
  · have : (v i - 1) * (v i + 1) = 0 := by ring_nf; omega
    rcases mul_eq_zero.mp this with h | h
    · left; omega
    · right; omega
  · intro j hj
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hrest j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end ZLIPPadding.Padding.F2L

open ZLIPPadding.Padding ZLIPPadding.Padding.F2L Matrix in
theorem solution (n : ℕ) (hn : 0 < n)
    (O : RMat n) (hO : Orthogonal O) :
    latticeAut O = (fun P => O * P * O.transpose) '' signedMatrices n := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.mp hO
  ext Q
  constructor
  · rintro ⟨hQ, hQL⟩
    set P := O.transpose * Q * O with hPdef
    have hQP : Q = O * P * O.transpose := by
      simp only [hPdef, ← mul_assoc]
      rw [hO', one_mul, mul_assoc, hO', mul_one]
    -- integer entries
    have hint : ∀ i j, ∃ m : ℤ, P i j = m := by
      intro i j
      have hmem : O.mulVec (fun k => ((Pi.single j (1:ℤ) : ZVec n) k : ℝ)) ∈ integerLattice O :=
        ⟨_, rfl⟩
      have : Q.mulVec (O.mulVec (fun k => ((Pi.single j (1:ℤ) : ZVec n) k : ℝ))) ∈
          integerLattice O := by
        rw [← hQL]; exact ⟨_, hmem, rfl⟩
      obtain ⟨w, hw⟩ := this
      refine ⟨w i, ?_⟩
      have hcol : P.mulVec (fun k => ((Pi.single j (1:ℤ) : ZVec n) k : ℝ)) = fun k => (w k : ℝ) := by
        rw [hPdef, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_mulVec, hO, one_mulVec]
      have := congrFun hcol i
      rw [← this]
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    choose m hm using hint
    have hPorth : P.transpose * P = 1 := by
      have e : P.transpose * P = O.transpose * (Q.transpose * (O * O.transpose) * Q) * O := by
        simp only [hPdef, transpose_mul, transpose_transpose, mul_assoc]
      rw [e, hO', mul_one, hQ, mul_one, hO]
    have hPorth' : P * P.transpose = 1 := mul_eq_one_comm.mp hPorth
    have hrow : ∀ i, ∑ j, m i j ^ 2 = 1 := by
      intro i
      have := congrFun (congrFun hPorth' i) i
      rw [mul_apply, one_apply_eq] at this
      simp only [transpose_apply, hm] at this
      exact_mod_cast (by simpa [sq] using this : ∑ j, ((m i j : ℝ)) ^ 2 = 1)
    have hcolsum : ∀ j, ∑ i, m i j ^ 2 = 1 := by
      intro j
      have := congrFun (congrFun hPorth j) j
      rw [mul_apply, one_apply_eq] at this
      simp only [transpose_apply, hm] at this
      exact_mod_cast (by simpa [sq] using this : ∑ i, ((m i j : ℝ)) ^ 2 = 1)
    choose p0 hp0 hp0z using fun i => unit_int_vec (m i) (hrow i)
    have hinj : Function.Injective p0 := by
      intro i i' hii
      by_contra hne
      have hsub : ({i, i'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => m k (p0 i) ^ 2) (fun k _ _ => sq_nonneg _)
      rw [hcolsum, Finset.sum_pair hne] at this
      have a1 : m i (p0 i) ^ 2 = 1 := by rcases hp0 i with h | h <;> rw [h] <;> norm_num
      have a2 : m i' (p0 i) ^ 2 = 1 := by
        rw [hii]; rcases hp0 i' with h | h <;> rw [h] <;> norm_num
      omega
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective p0 (Finite.injective_iff_bijective.mp hinj)
    refine ⟨P, ⟨p, fun i => decide (m i (p0 i) = -1), fun i j => ?_⟩, hQP.symm⟩
    show P i j = if j = p0 i then (if decide (m i (p0 i) = -1) then -1 else 1) else 0
    rw [hm]
    by_cases hj : j = p0 i
    · subst hj
      rw [if_pos rfl]
      rcases hp0 i with h | h <;> simp [h]
    · rw [if_neg hj, hp0z i j hj]; simp
  · rintro ⟨P, ⟨p, s, hPs⟩, rfl⟩
    have h : IsSigned P p s := hPs
    have hPT : P.transpose * P = 1 := signed_orth h
    have hQ : Orthogonal (O * P * O.transpose) := by
      show (O * P * O.transpose).transpose * (O * P * O.transpose) = 1
      have e : (O * P * O.transpose).transpose * (O * P * O.transpose)
          = O * (P.transpose * (O.transpose * O) * P) * O.transpose := by
        simp only [transpose_mul, transpose_transpose, mul_assoc]
      rw [e, hO, mul_one, hPT, mul_one, hO']
    refine ⟨hQ, le_antisymm (image_sub hO h) ?_⟩
    intro x hx
    have hQQ : (O * P * O.transpose) * (O * P * O.transpose).transpose = 1 := mul_eq_one_comm.mp hQ
    have hT : (O * P * O.transpose).transpose = O * P.transpose * O.transpose := by
      rw [transpose_mul, transpose_mul, transpose_transpose, mul_assoc]
    refine ⟨(O * P * O.transpose).transpose.mulVec x, ?_, ?_⟩
    · rw [hT]; exact image_sub hO (signed_transpose h) ⟨x, hx, rfl⟩
    · rw [mulVec_mulVec, hQQ, one_mulVec]
