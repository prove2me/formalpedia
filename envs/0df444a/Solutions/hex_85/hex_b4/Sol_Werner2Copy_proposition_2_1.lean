-- Prove2me | solution 1 for Werner2Copy.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:52:22.979915+00:00
-- url     : https://prove2.me/submissions/31249077-a7a6-4519-82e1-3fac7d884e27

import Mathlib
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

namespace WTakagi

/-- A phase that makes the mixed term real after division by the off-diagonal entry. -/
private lemma phase (B C : ℂ) : ∃ y : ℂ, y ≠ 0 ∧ ∃ t : ℝ, B*y + C*conj y = t := by
  have aux (y : ℂ) (h : (B-conj C)*y = conj ((B-conj C)*y)) :
      ∃ t : ℝ, B*y + C*conj y = t := by
    simp only [map_mul, map_sub, Complex.conj_conj] at h
    have he : conj (B*y+C*conj y) = B*y+C*conj y := by
      simp only [map_add, map_mul, Complex.conj_conj]
      linear_combination -h
    exact Complex.conj_eq_iff_real.mp he
  by_cases h : B - conj C = 0
  · exact ⟨1, one_ne_zero, aux 1 (by rw [h, zero_mul, map_zero])⟩
  · exact ⟨conj (B - conj C), (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h,
      aux _ (by rw [Complex.mul_conj, Complex.conj_ofReal])⟩

private lemma rotation_coeffs (D B C : ℂ) (hd : D ≠ 0) :
    ∃ a b : ℂ, conj a = a ∧ a*a + conj b*b = 1 ∧
      (a*a - conj b*b)*D + 2*a*(B*b + C*conj b) = 0 := by
  obtain ⟨y, hy, t, ht⟩ := phase (B / D) (C / D)
  have he : B*y + C*conj y = t*D := by
    field_simp at ht
    linear_combination ht
  let x := Real.sqrt (t^2 + Complex.normSq y) - t
  have hy' := Complex.normSq_pos.mpr hy
  have hx : x*x - Complex.normSq y + 2*x*t = 0 := by
    dsimp [x]
    nlinarith [Real.sq_sqrt (show 0 ≤ t^2 + Complex.normSq y by positivity)]
  let s := Real.sqrt (x^2 + Complex.normSq y)
  have hs : s^2 = x^2 + Complex.normSq y := Real.sq_sqrt (by positivity)
  have hs' : (s : ℂ) ≠ 0 := by dsimp [s]; positivity
  have hsC : (s : ℂ)^2 = (x : ℂ)^2 + conj y*y := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hs
  have hxC : (x : ℂ)*x - conj y*y + 2*x*t = 0 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hx
  refine ⟨(x : ℂ)/s, y/s, by simp, ?_, ?_⟩
  · rw [map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination -hsC
  · rw [map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination D * hxC + 2 * (x : ℂ) * he

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}

/-- A complex plane rotation supported on columns i and j. -/
private def plane (i j : ι) (a b : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l =>
    if l = i then (if k = i then a else 0) + (if k = j then b else 0)
    else if l = j then (if k = i then -conj b else 0) + (if k = j then a else 0)
    else if k = l then 1 else 0

private lemma right (i j : ι) (a b : ℂ) (M : Matrix ι ι ℂ)
    (k l : ι) :
    (M * plane i j a b) k l =
      if l = i then M k i * a + M k j * b
      else if l = j then M k i * -conj b + M k j * a
      else M k l := by
  by_cases hl : l = i
  · simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  by_cases hn : l = j
  · subst l; simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  simp [hl, hn, mul_apply, plane, mul_ite]

private lemma left (i j : ι) (a b : ℂ) (ha : conj a = a)
    (M : Matrix ι ι ℂ) (k l : ι) :
    ((plane i j a b)ᴴ * M) k l =
      if k = i then a * M i l + conj b * M j l
      else if k = j then -b * M i l + a * M j l
      else M k l := by
  have h := congrArg (conj : ℂ → ℂ) (right i j a b Mᴴ l k)
  change (Mᴴ * plane i j a b)ᴴ k l = _ at h
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  split_ifs at h ⊢ <;>
    simpa [Complex.star_def, ha, mul_comm] using h

private lemma plane_mem (hij : i ≠ j) (a b : ℂ) (ha : conj a = a)
    (hu : a*a + conj b*b = 1) : plane i j a b ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext k l
  rw [left i j a b ha]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l; simpa [plane, hij, hij.symm] using hu
    by_cases hl' : l = j
    · subst l; simp [plane, hij, hij.symm, one_apply]; ring
    simp [plane, hl, hl', Ne.symm hl, Ne.symm hl', one_apply]
  by_cases hk' : k = j
  · subst k
    by_cases hl : l = i
    · subst l; simp [plane, hij, hij.symm, one_apply]; ring
    by_cases hl' : l = j
    · subst l; simp [plane, hij, hij.symm]; linear_combination hu
    simp [plane, hl, hl', Ne.symm hl, Ne.symm hl', one_apply]
  by_cases hl : l = i
  · subst l; simp [plane, hk, hk', one_apply]
  by_cases hl' : l = j
  · subst l; simp [plane, hk, hk', hij.symm, one_apply]
  simp [plane, hk, hk', hl, hl', one_apply]

private def energy (M : Matrix ι ι ℂ) : ℝ := ∑ k, Complex.normSq (M k k)

private lemma leftT (i j : ι) (a b : ℂ)
    (M : Matrix ι ι ℂ) (k l : ι) :
    ((plane i j a b)ᵀ * M) k l =
      if k = i then M i l * a + M j l * b
      else if k = j then M i l * -conj b + M j l * a
      else M k l := by
  have h := right i j a b Mᵀ l k
  change ((plane i j a b)ᵀ * M)ᵀ l k = _
  rw [transpose_mul, transpose_transpose]
  exact h

private lemma pair (a b : ℂ) (ha : conj a = a) (hu : a*a + conj b*b = 1) (x y : ℂ) :
    Complex.normSq (x*a + y*b) + Complex.normSq (x*(-conj b) + y*a) =
      Complex.normSq x + Complex.normSq y := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, map_add, map_mul,
    map_neg, ha, Complex.conj_conj]
  linear_combination (conj x*x + conj y*y)*hu

/-- Each of the two rotations preserves the sum of squared moduli of the four entries
on the selected principal block. -/
private lemma block_energy (A : Matrix ι ι ℂ) (hij : i ≠ j)
    (a b : ℂ) (ha : conj a = a) (hu : a*a + conj b*b = 1) :
    let R := plane i j a b
    let T := Rᵀ * A * R
    Complex.normSq (T i i) + Complex.normSq (T i j) +
      (Complex.normSq (T j i) + Complex.normSq (T j j)) =
    Complex.normSq (A i i) + Complex.normSq (A j i) +
      (Complex.normSq (A i j) + Complex.normSq (A j j)) := by
  let S := (plane i j a b)ᵀ * A
  have r0 (k : ι) :
      Complex.normSq ((S * plane i j a b) k i) + Complex.normSq ((S * plane i j a b) k j) =
        Complex.normSq (S k i) + Complex.normSq (S k j) := by
    simp only [right, if_neg hij.symm, if_true]
    exact pair a b ha hu _ _
  have l0 (k : ι) : Complex.normSq (S i k) + Complex.normSq (S j k) =
        Complex.normSq (A i k) + Complex.normSq (A j k) := by
    simp only [S, leftT, if_neg hij.symm, if_true]
    exact pair a b ha hu _ _
  dsimp only
  exact (congrArg₂ (· + ·) (r0 i) (r0 j)).trans
    ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (l0 i) (l0 j)))

/-- A nonzero off-diagonal entry can be removed by a plane congruence, strictly
increasing the sum of squared moduli on the diagonal. -/
private lemma improve (A : Matrix ι ι ℂ) (hs : Aᵀ = A) (hij : i ≠ j) (h : A i j ≠ 0) :
    ∃ R ∈ unitaryGroup ι ℂ, energy A < energy (Rᵀ * A * R) := by
  have he : A j i = A i j := congrArg (fun M => M i j) hs
  obtain ⟨a,b,ha,hu,hd⟩ := rotation_coeffs (A i j) (A j j / 2) (-A i i / 2) h
  let R := plane i j a b
  let T := Rᵀ * A * R
  have h₁ : T i j = 0 := by
    simp only [T, R, right, leftT, if_neg hij.symm, if_true, he]
    linear_combination hd
  have h₂ : T j i = 0 := by
    simp only [T, R, right, leftT, if_neg hij.symm, if_true, he]
    linear_combination hd
  have hsum := block_energy A hij a b ha hu
  dsimp only at hsum
  change Complex.normSq (T i i) + Complex.normSq (T i j) +
      (Complex.normSq (T j i) + Complex.normSq (T j j)) = _ at hsum
  rw [h₁, h₂, he, map_zero] at hsum
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (T k k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (A k k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp only [T, R, right, leftT, if_neg hk.1, if_neg hk.2]
  refine ⟨R, plane_mem hij a b ha hu, ?_⟩
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  change energy A < energy T
  unfold energy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj,
      ← Finset.sum_erase_add _ (fun k => Complex.normSq (T k k)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj, hrest]
  linarith [Complex.normSq_pos.mpr h]

open scoped Matrix.Norms.Elementwise in
private lemma compact_unitaries :
    IsCompact (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset
  · have h : Continuous (fun A : Matrix ι ι ℂ => A * Aᴴ) :=
      continuous_id.matrix_mul continuous_id.matrix_conjTranspose
    have e : (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        {A : Matrix ι ι ℂ | A * Aᴴ = 1} :=
      Set.ext fun A => mem_unitaryGroup_iff (A := A)
    rw [e]
    exact isClosed_eq h continuous_const
  · intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hA

/-- A complex symmetric matrix admits a diagonal unitary congruence. Its diagonal
coefficients may have arbitrary phases. -/
theorem diagonalize {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hs : Aᵀ = A) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∃ z : ι → ℂ, A = U * diagonal z * Uᵀ := by
  have hc : Continuous (fun Q : Matrix ι ι ℂ => Qᵀ * A * Q) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have he : Continuous (fun Q : Matrix ι ι ℂ => energy (Qᵀ * A * Q)) :=
    continuous_finsetSum _ fun k _ => Complex.continuous_normSq.comp (hc.matrix_elem k k)
  have hne : (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)).Nonempty :=
    ⟨1, (unitaryGroup ι ℂ).one_mem⟩
  obtain ⟨Q, hQ, hm⟩ := compact_unitaries.exists_isMaxOn hne he.continuousOn
  have hd : (Qᵀ * A * Q).IsDiag := by
    intro i j hij
    by_contra h
    have hsym : (Qᵀ * A * Q)ᵀ = Qᵀ * A * Q := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
    obtain ⟨R,hR,hlt⟩ := improve _ hsym hij h
    have hmax : energy ((Q * R)ᵀ * A * (Q * R)) ≤ energy (Qᵀ * A * Q) :=
      hm ((unitaryGroup ι ℂ).mul_mem hQ hR)
    exact hlt.not_ge (by simpa only [transpose_mul, Matrix.mul_assoc] using hmax)
  have h₁ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp hQ
  have h₂ : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQ
  refine ⟨(Qᴴ)ᵀ, ?_, ?_, (Qᵀ * A * Q).diag, ?_⟩
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, h₁, transpose_one]
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, h₂, transpose_one]
  · rw [hd.diagonal_diag, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul, h₂, transpose_one, Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]

end WTakagi
end

open Matrix Werner2Copy
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace WTakagi

/-- Absorb the phase of each diagonal coefficient into its column. -/
private lemma phase_root (z : ℂ) :
    ∃ u : ℂ, conj u * u = 1 ∧ (‖z‖ : ℂ) * (u * u) = z := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z / (‖z‖ : ℂ)) (n := 2) (by decide)
  refine ⟨u, ?_, ?_⟩
  · rw [Complex.conj_mul', ← Complex.ofReal_pow, ← norm_pow, hu, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hz, Complex.ofReal_one]
  · rw [← sq, hu, mul_div_cancel₀]
    exact_mod_cast hz

end WTakagi

theorem solution (n : ℕ) (ψ : Fin n × Fin n → ℂ) (hψ : ∀ i j, ψ (i, j) = ψ (j, i)) :
    ∃ s : Fin n → ℝ, (∀ k, 0 ≤ s k) ∧ Antitone s ∧
      ∃ v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ψ = ∑ k, (s k : ℂ) • tensor (fun i => v k i) (fun i => v k i) := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ψ (i,j)
  have hA : Aᵀ = A := Matrix.ext fun i j => hψ j i
  obtain ⟨U,hU,_,z,hz⟩ := WTakagi.diagonalize A hA
  choose u hu he using fun k => WTakagi.phase_root (z k)
  let f : Fin n → ℝ := fun k => -‖z k‖
  let e := Tuple.sort f
  let w : Fin n → EuclideanSpace ℂ (Fin n) := fun k => WithLp.toLp 2 (fun i => U i k)
  have hw : ∀ i j, ⟪w i,w j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (Uᴴ * U) i j = _
    rw [hU, Matrix.one_apply]
  let b : Fin n → EuclideanSpace ℂ (Fin n) := fun k => u (e k) • w (e k)
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [b]
    rw [inner_smul_left, inner_smul_right, hw]
    by_cases h : i = j
    · subst j
      simp [hu]
    · simp [h, e.injective.ne h]
  have ht := hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨fun k => ‖z (e k)‖, fun k => norm_nonneg _, ?_, OrthonormalBasis.mk hb ht.ge, ?_⟩
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)
  · rw [OrthonormalBasis.coe_mk]
    funext p
    obtain ⟨i,j⟩ := p
    change A i j = _
    rw [hz, Matrix.mul_apply, Finset.sum_apply]
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro k
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      b, w, PiLp.smul_apply, tensor, Equiv.apply_symm_apply]
    linear_combination -(U i k * U j k) * he k
