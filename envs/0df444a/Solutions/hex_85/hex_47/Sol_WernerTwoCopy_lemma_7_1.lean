-- Prove2me | solution 1 for WernerTwoCopy.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:44:21.734496+00:00
-- url     : https://prove2.me/submissions/d66faed7-2243-40b3-928f-3c06c81a6d4e

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped Matrix ComplexOrder

noncomputable section

namespace WGram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- A rectangular coordinate map, zero on the null eigenspace. -/
private lemma compress (d : ι → ℝ) (hd : Fintype.card {i // d i ≠ 0} ≤ r) :
    ∃ E : Matrix ι (Fin r) ℂ, E * Eᴴ = diagonal (fun i => if d i = 0 then (0 : ℂ) else 1) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {i // d i ≠ 0} ≤ Fintype.card (Fin r) by simpa using hd)
  let E : Matrix ι (Fin r) ℂ := of fun i j =>
    if h : d i ≠ 0 then (if e ⟨i, h⟩ = j then 1 else 0) else 0
  refine ⟨E, ?_⟩
  ext i j
  by_cases hi : d i = 0
  · simp [Matrix.mul_apply, E, hi, diagonal_apply]
  by_cases hj : d j = 0
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [Matrix.mul_apply, E, hj, hij]
  simp [Matrix.mul_apply, E, hi, hj, diagonal_apply, e.injective.eq_iff,
    Subtype.ext_iff, eq_comm]

/-- Split each nonzero singular value equally between the two factors. -/
private lemma balance (A U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (d : ι → ℝ)
    (hn : ∀ i, 0 ≤ d i) (ha : Aᴴ * A = diagonal fun i => (d i : ℂ))
    (hd : Fintype.card {i // d i ≠ 0} ≤ r) :
    ∃ X Y : Matrix ι (Fin r) ℂ, A * Uᴴ = X * Yᴴ ∧ Xᴴ * X = Yᴴ * Y := by
  obtain ⟨E, he⟩ := compress d hd
  let t : ι → ℂ := fun i => Real.sqrt (Real.sqrt (d i))
  let D : Matrix ι ι ℂ := diagonal t
  let F : Matrix ι ι ℂ := diagonal fun i => (t i)⁻¹
  have ht (i : ι) : t i ^ 4 = (d i : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    simp [t, ← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hn i)]
  have hD : Dᴴ = D := by
    rw [show D = diagonal t by rfl, diagonal_conjTranspose]
    congr 1
    funext i
    simp [t]
  have hF : Fᴴ = F := by
    unfold F
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [t]
  have hGram : F * (Aᴴ * A) * F = D * D := by
    unfold D F
    rw [ha, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← ht i]
    by_cases h : t i = 0
    · simp [h]
    · field_simp
  have hrec : A * (F * (E * Eᴴ) * D) = A := by
    apply sub_eq_zero.mp
    conv_lhs => rhs; rw [← Matrix.mul_one A]
    rw [← Matrix.mul_sub, ← Matrix.conjTranspose_mul_self_mul_eq_zero, ha, Matrix.mul_sub,
      Matrix.mul_one, he]
    unfold D F
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
    congr 1
    funext i
    by_cases h : d i = 0
    · simp [h]
    · have hnz : t i ≠ 0 := by
        intro hz
        have := ht i
        apply h
        simpa [hz] using this.symm
      simp [h, hnz]
  refine ⟨A * F * E, U * D * E, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, hD]
    calc
      A * Uᴴ = A * (F * (E * Eᴴ) * D) * Uᴴ := by rw [hrec]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [conjTranspose_mul, conjTranspose_mul, hF, conjTranspose_mul, conjTranspose_mul, hD]
    calc
      _ = Eᴴ * (F * (Aᴴ * A) * F) * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * (D * (Uᴴ * U) * D) * E := by rw [hGram, hu, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- A balanced factorization through any width at least the rank. -/
theorem factor (C : Matrix ι ι ℂ) (hc : C.rank ≤ r) :
    ∃ X Y : Matrix ι (Fin r) ℂ, C = X * Yᴴ ∧ Xᴴ * X = Yᴴ * Y := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self C
  let U : Matrix ι ι ℂ := hp.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := hp.isHermitian.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := hp.isHermitian.eigenvectorUnitary.property.2
  have ha : (C * U)ᴴ * (C * U) =
      diagonal fun i => (hp.isHermitian.eigenvalues i : ℂ) := by
    have h := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, ← Matrix.mul_assoc]
    exact h
  have hd : Fintype.card {i // hp.isHermitian.eigenvalues i ≠ 0} ≤ r := by
    rw [← hp.isHermitian.rank_eq_card_non_zero_eigs, Matrix.rank_conjTranspose_mul_self]
    exact hc
  obtain ⟨X, Y, hXY, hG⟩ := balance (C * U) U hu _ hp.eigenvalues_nonneg ha hd
  rw [Matrix.mul_assoc, hu', Matrix.mul_one] at hXY
  exact ⟨X, Y, hXY, hG⟩

end WGram
end

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

namespace WFlat

/-- The phase of the complex coordinate makes the mixed term a real multiple of the
difference between the two diagonal entries. -/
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
  · exact ⟨conj (B - conj C), by exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h, aux _ (by rw [Complex.mul_conj, Complex.conj_ofReal])⟩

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

variable {r : ℕ} {i j : Fin r}

/-- A complex plane rotation supported on columns i and j. -/
private def plane (i j : Fin r) (a b : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun k l =>
    if l = i then (if k = i then a else 0) + (if k = j then b else 0)
    else if l = j then (if k = i then -conj b else 0) + (if k = j then a else 0)
    else if k = l then 1 else 0

private lemma right (i j : Fin r) (a b : ℂ) (M : Matrix (Fin r) (Fin r) ℂ)
    (k l : Fin r) :
    (M * plane i j a b) k l =
      if l = i then M k i * a + M k j * b
      else if l = j then M k i * -conj b + M k j * a
      else M k l := by
  by_cases hl : l = i
  · simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  by_cases hn : l = j
  · subst l; simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  simp [hl, hn, mul_apply, plane, mul_ite]

private lemma left (i j : Fin r) (a b : ℂ) (ha : conj a = a)
    (M : Matrix (Fin r) (Fin r) ℂ) (k l : Fin r) :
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
    (hu : a*a + conj b*b = 1) : plane i j a b ∈ unitaryGroup (Fin r) ℂ := by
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

private def energy (M : Matrix (Fin r) (Fin r) ℂ) : ℝ := ∑ k, Complex.normSq (M k k)

private lemma smaller (u v z : ℂ) (h : u ≠ v) (hz : z + z = u + v) :
    Complex.normSq z + Complex.normSq z < Complex.normSq u + Complex.normSq v := by
  have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have hz' := congrArg Complex.normSq hz
  rw [Complex.normSq_add, Complex.normSq_add, Complex.mul_conj, Complex.ofReal_re] at hz'
  rw [Complex.normSq_sub] at hpos
  linarith

/-- If two diagonal entries differ, equalizing that pair strictly decreases
the squared Euclidean norm of the diagonal. -/
private lemma improve (A : Matrix (Fin r) (Fin r) ℂ) (h : A i i ≠ A j j) :
    ∃ R ∈ unitaryGroup (Fin r) ℂ, energy (Rᴴ * A * R) < energy A := by
  have hij : i ≠ j := fun h' => h (by rw [h'])
  obtain ⟨a,b,ha,hu,hd⟩ := rotation_coeffs (A i i - A j j) (A i j) (A j i) (sub_ne_zero.mpr h)
  let R := plane i j a b
  let T := Rᴴ * A * R
  have he : T i i = T j j := by
    dsimp [T, R]
    simp only [right, left _ _ _ _ ha, if_neg hij.symm, if_true]
    linear_combination hd
  have hs : T i i + T j j = A i i + A j j := by
    dsimp [T, R]
    simp only [right, left _ _ _ _ ha, if_neg hij.symm, if_true]
    linear_combination (A i i + A j j)*hu
  have hsum := smaller _ _ _ h (show T i i + T i i = A i i + A j j by rw [← hs, he])
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (T k k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (A k k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    dsimp [T, R]
    simp only [right, left _ _ _ _ ha, if_neg hk.1, if_neg hk.2]
  refine ⟨R, plane_mem hij a b ha hu, ?_⟩
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  change energy T < energy A
  unfold energy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj,
      ← Finset.sum_erase_add _ (fun k => Complex.normSq (A k k)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj, hrest, ← he]
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma compact_unitaries :
    IsCompact (unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) := by
  apply (isCompact_closedBall (0 : Matrix (Fin r) (Fin r) ℂ) 1).of_isClosed_subset
  · have h : Continuous (fun A : Matrix (Fin r) (Fin r) ℂ => A * Aᴴ) :=
      continuous_id.matrix_mul continuous_id.matrix_conjTranspose
    have e : (unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) =
        {A : Matrix (Fin r) (Fin r) ℂ | A * Aᴴ = 1} :=
      Set.ext fun A => mem_unitaryGroup_iff (A := A)
    rw [e]
    exact isClosed_eq h continuous_const
  · intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hA

theorem flat {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q * Qᴴ = 1 ∧ ∀ i j, (Qᴴ * K * Q) i i = (Qᴴ * K * Q) j j := by
  have hc : Continuous (fun Q : Matrix (Fin r) (Fin r) ℂ => Qᴴ * K * Q) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  have he : Continuous (fun Q : Matrix (Fin r) (Fin r) ℂ => energy (Qᴴ * K * Q)) :=
    continuous_finsetSum _ fun k _ => Complex.continuous_normSq.comp (hc.matrix_elem k k)
  have hne : (unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)).Nonempty :=
    ⟨1, (unitaryGroup (Fin r) ℂ).one_mem⟩
  obtain ⟨Q, hQ, hm⟩ := compact_unitaries.exists_isMinOn hne he.continuousOn
  refine ⟨Q, mem_unitaryGroup_iff.mp hQ, ?_⟩
  intro i j
  by_contra h
  obtain ⟨R,hR,hlt⟩ := improve _ h
  have hmin : energy (Qᴴ * K * Q) ≤ energy ((Q * R)ᴴ * K * (Q * R)) :=
    hm ((unitaryGroup (Fin r) ℂ).mul_mem hQ hR)
  exact hlt.not_ge (by simpa only [conjTranspose_mul, Matrix.mul_assoc] using hmin)

theorem flatTrace {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q * Qᴴ = 1 ∧ ∀ i, (Qᴴ * K * Q) i i = K.trace / r := by
  obtain ⟨Q,hQ,h⟩ := flat K
  refine ⟨Q,hQ,?_⟩
  intro i
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  apply (eq_div_iff hr).mpr
  calc
    _ = (Qᴴ * K * Q).trace := by
      simp only [trace, diag_apply]
      simp_rw [fun j => h j i]
      simp [mul_comm]
    _ = K.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

end WFlat
end

open Matrix WernerTwoCopy
open scoped Matrix ComplexOrder
noncomputable section
namespace WBalance

variable {ι : Type} [Fintype ι] {r : ℕ}

omit [Fintype ι] in
theorem decomp (X Y : Matrix ι (Fin r) ℂ) :
    X * Yᴴ = ∑ i, outer (fun a => X a i) (fun a => Y a i) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, outer,
    vecMulVec_apply, Pi.star_apply]

theorem rotate [DecidableEq ι] (C : Matrix ι ι ℂ) (hc : C.rank ≤ r) :
    ∃ X Y : Matrix ι (Fin r) ℂ, C = X * Yᴴ ∧ Xᴴ * X = Yᴴ * Y ∧
      ∀ i, (Yᴴ * X) i i = C.trace / r := by
  obtain ⟨X,Y,hcxy,hg⟩ := WGram.factor C hc
  obtain ⟨Q,hQ,hflat⟩ := WFlat.flatTrace (Yᴴ * X)
  refine ⟨X * Q, Y * Q, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X, hQ, Matrix.mul_one, hcxy]
  · rw [conjTranspose_mul, conjTranspose_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (Qᴴ * Yᴴ) Y Q, Matrix.mul_assoc Qᴴ Xᴴ X,
      Matrix.mul_assoc Qᴴ Yᴴ Y, hg]
  · intro i
    rw [hcxy, trace_mul_comm, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using hflat i

end WBalance
end

open Matrix WernerTwoCopy
open scoped ComplexOrder

theorem solution (N r : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) (hC : C.rank ≤ r) (hrN : r ≤ N) :
    ∃ (x y : Fin r → Fin N → ℂ) (G : Matrix (Fin r) (Fin r) ℂ),
      G.PosSemidef ∧
      C = ∑ i, outer (x i) (y i) ∧
      (∀ i j, star (x i) ⬝ᵥ x j = G i j ∧ star (y i) ⬝ᵥ y j = G i j) ∧
      ∀ i, star (y i) ⬝ᵥ x i = C.trace / r := by
  have _ := hrN
  obtain ⟨X,Y,hc,hg,ht⟩ := WBalance.rotate C hC
  refine ⟨fun i a => X a i, fun i a => Y a i, Xᴴ * X,
    posSemidef_conjTranspose_mul_self X, hc.trans (WBalance.decomp X Y), ?_, ht⟩
  exact fun i j => ⟨rfl, congrFun (congrFun hg.symm i) j⟩
