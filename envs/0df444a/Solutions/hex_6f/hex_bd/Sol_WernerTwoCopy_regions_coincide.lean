-- Prove2me | solution 1 for WernerTwoCopy.regions_coincide
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:44:21.735477+00:00
-- url     : https://prove2.me/submissions/3fbc60b3-7f67-426e-a929-499c1ca3e6f4

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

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

open Matrix
open scoped Matrix ComplexOrder
noncomputable section
namespace WPair

variable {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]

def ip (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

def op (x y : ι → ℂ) : Matrix ι ι ℂ := vecMulVec x (star y)

def pt1 (A : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b d => ∑ a, A (a,b) (a,d)

def pt2 (A : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a c => ∑ b, A (a,b) (c,b)

def hs (A B : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, (star (A i j) * B i j).re

def pair (A B : Matrix (α × β) (α × β) ℂ) : ℝ :=
  hs (pt1 A) (pt1 B) + hs (pt2 A) (pt2 B)

end WPair
end

open Matrix
open scoped Matrix ComplexOrder
noncomputable section
namespace WPair

variable {α β : Type}

private abbrev Grid (α β : Type) := (α × β) × (α × β)

private def rowFlip : Grid α β ≃ Grid α β where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def colFlip : Grid α β ≃ Grid α β where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype α] [Fintype β]

/-- Antisymmetrizing separately in the two pairs of indices gives a sum of squares. -/
private lemma grid_nonneg (t : Grid α β → ℂ) :
    0 ≤ (∑ p, star (t p) * (t p + t p.swap - (t (rowFlip p) + t (colFlip p)))).re := by
  let r (p : Grid α β) := t p + t p.swap - (t (rowFlip p) + t (colFlip p))
  let g (p : Grid α β) := star (t p) * r p
  have h : (∑ p, star (r p) * r p) = 4 * ∑ p, g p := by
    calc
      _ = ∑ p, (g p + g ((Equiv.prodComm _ _) p) + g (rowFlip p) + g (colFlip p)) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨⟨a,b⟩,c,d⟩ -
        simp only [g, r, Equiv.prodComm_apply, rowFlip, colFlip, Equiv.coe_fn_mk,
          Prod.swap_prod_mk, star_sub, star_add]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp, Equiv.sum_comp, Equiv.sum_comp]
        ring
  have hh : 0 ≤ (∑ p, star (r p) * r p).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg ?_
    intro p _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  rw [h] at hh
  change 0 ≤ (∑ p, g p).re
  simpa using hh

private def mixedTerm (x y z w : α × β → ℂ) (p : Grid α β) : ℂ :=
  star (x p.1 * w p.2) * (z (rowFlip p).1 * y (rowFlip p).2 +
    z (colFlip p).1 * y (colFlip p).2)

private lemma pair_expand (x y z w : α × β → ℂ) :
    pair (op x y) (op z w) = (∑ p, mixedTerm x y z w p).re := by
  simp only [pair, hs, pt1, pt2, Matrix.of_apply, op, Matrix.vecMulVec_apply,
    Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul_sum, Complex.re_sum,
    mixedTerm, mul_add, Finset.sum_add_distrib, Complex.add_re, Fintype.sum_prod_type]
  congr 1
  · conv_lhs =>
      enter [2, b]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [rowFlip, Equiv.coe_fn_mk]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp only [colFlip, Equiv.coe_fn_mk]
    congr 1
    ring

theorem cross (x y z w : α × β → ℂ) :
    pair (op x y) (op z w) = pair (op w y) (op z x) := by
  rw [pair_expand, pair_expand, ← (Equiv.prodComm _ _).sum_comp (mixedTerm w y z x)]
  congr 1
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨a,b⟩,c,d⟩ -
  simp only [mixedTerm, Equiv.prodComm_apply, rowFlip, colFlip, Equiv.coe_fn_mk,
    Prod.swap_prod_mk, star_mul]
  ring

theorem one (x y : α × β → ℂ) :
    pair (op x y) (op x y) ≤ (ip x x).re * (ip y y).re + ‖ip y x‖ ^ 2 := by
  let t (p : Grid α β) := x p.1 * y p.2
  have h := grid_nonneg t
  have hr : (∑ p, star (t p) * t p) = ip x x * ip y y := by
    rw [Fintype.sum_prod_type]
    unfold ip
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [t, star_mul]
    ring
  have hs' : (∑ p, star (t p) * t p.swap) = star (ip y x) * ip y x := by
    rw [Fintype.sum_prod_type]
    unfold ip
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [t, Prod.swap_prod_mk, star_mul, star_star]
    ring
  have hx : (ip x x).im = 0 := by
    simp only [ip, Complex.im_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_im, Finset.sum_const_zero]
  rw [show (∑ p, star (t p) * (t p + t p.swap - (t (rowFlip p) + t (colFlip p)))) =
      (∑ p, star (t p) * t p) + (∑ p, star (t p) * t p.swap) -
        ∑ p, mixedTerm x y x y p by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [mul_sub, mul_add]; rfl,
    hr, hs', Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, hx, zero_mul, sub_zero] at h
  rw [pair_expand]
  exact sub_nonneg.mp h

end WPair
end

open Matrix WernerTwoCopy
open scoped Matrix ComplexOrder
noncomputable section
namespace WPair
variable {α β ι κ σ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype σ]

theorem hs_self (A : Matrix ι κ ℂ) : hs A A = frobSq A := by
  simp only [hs, frobSq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem frob_trace (A : Matrix ι κ ℂ) : frobSq A = (Aᴴ * A).trace.re := by
  rw [← hs_self]
  simp only [hs, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_comm

theorem frob_gram (X Y : Matrix ι κ ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    frobSq (X * Yᴴ) = frobSq (Xᴴ * X) := by
  rw [frob_trace, frob_trace (Xᴴ * X), conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, trace_mul_cycle, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc, ← h]

private lemma aux_re (x y : ℂ) :
    2 * (star x * y).re ≤ (star x * x).re + (star y * y).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]

theorem hs_le (A B : Matrix ι κ ℂ) : 2 * hs A B ≤ hs A A + hs B B := by
  simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => aux_re _ _

theorem pair_le (A B : Matrix (α × β) (α × β) ℂ) :
    2 * pair A B ≤ pair A A + pair B B := by
  unfold pair
  linarith [hs_le (pt1 A) (pt1 B), hs_le (pt2 A) (pt2 B)]

private lemma hs_sum (A B : σ → Matrix ι κ ℂ) :
    hs (∑ i, A i) (∑ j, B j) = ∑ i, ∑ j, hs (A i) (B j) := by
  have l (M : Matrix ι κ ℂ) : hs (∑ i, A i) M = ∑ i, hs (A i) M := by
    simp only [hs, Matrix.sum_apply, star_sum, Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm (f := fun i a => ∑ b, (star (A i a b) * M a b).re)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [l]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hs, Matrix.sum_apply, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm (f := fun j a => ∑ b, (star (A i a b) * B j a b).re)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pair_sum (A : σ → Matrix (α × β) (α × β) ℂ) :
    pair (∑ i, A i) (∑ i, A i) = ∑ i, ∑ j, pair (A i) (A j) := by
  have h1 : pt1 (∑ i, A i) = ∑ i, pt1 (A i) := by
    ext i j
    simp only [pt1, of_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  have h2 : pt2 (∑ i, A i) = ∑ i, pt2 (A i) := by
    ext i j
    simp only [pt2, of_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  simp only [pair, h1, h2, hs_sum, Finset.sum_add_distrib]

theorem diag_real (x : ι → ℂ) : ‖ip x x‖ ^ 2 = (ip x x).re ^ 2 := by
  have him : (ip x x).im = 0 := by
    simp only [ip, Complex.im_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_im, Finset.sum_const_zero]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
  ring

end WPair
end

open Matrix WernerTwoCopy
open scoped Matrix ComplexOrder
noncomputable section
namespace WPair

variable {r : ℕ} {α β : Type} [Fintype α] [Fintype β]

private theorem combine (hr : 1 ≤ r) (P : Fin r → Fin r → ℝ) (G : Matrix (Fin r) (Fin r) ℂ)
    (t : ℝ)
    (h : ∀ i j, 2 * P i j ≤ ‖G i i‖ ^ 2 + ‖G j j‖ ^ 2 + 2 * ‖G i j‖ ^ 2 +
      if i = j then 2 * (t - ‖G i i‖ ^ 2) else 0) :
    ∑ i, ∑ j, P i j ≤ r * frobSq G + r * t := by
  have hdiag : (∑ i, ‖G i i‖ ^ 2) ≤ frobSq G := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => ‖G i j‖ ^ 2) (by intros; positivity)
      (Finset.mem_univ i)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum
  unfold frobSq at *
  linarith [mul_le_mul_of_nonneg_left hdiag (sub_nonneg.mpr hr')]

theorem estimate (hr : 1 ≤ r) (x y : Fin r → α × β → ℂ)
    (G : Matrix (Fin r) (Fin r) ℂ) (τ : ℂ)
    (hx : ∀ i j, ip (x i) (x j) = G i j) (hy : ∀ i j, ip (y i) (y j) = G i j)
    (ht : ∀ i, ip (y i) (x i) = τ) :
    pair (∑ i, op (x i) (y i)) (∑ i, op (x i) (y i)) ≤ r * frobSq G + r * ‖τ‖ ^ 2 := by
  rw [pair_sum]
  apply combine hr
  intro i j
  have hd (k : Fin r) : ‖G k k‖ ^ 2 = (G k k).re ^ 2 := by
    rw [← hx]
    exact diag_real _
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, hd]
    have h := one (x i) (y i)
    rw [hx,hy,ht] at h
    linarith
  · rw [if_neg hij, add_zero, hd i, hd j, cross]
    have h1 := one (y j) (y i)
    have h2 := one (x j) (x i)
    simp only [hx, hy] at h1 h2
    linarith [pair_le (op (y j) (y i)) (op (x j) (x i)),
      sq_nonneg ((G i i).re - (G j j).re)]

end WPair
end

open Matrix WernerTwoCopy
open scoped ComplexOrder
namespace WMain

/-- The bound holds over arbitrary finite index types, even for width exceeding dimension. -/
theorem bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (r : ℕ) (hr : 1 ≤ r) (C : Matrix (α × β) (α × β) ℂ) (hC : C.rank ≤ r) :
    frobSq (tr1 C) + frobSq (tr2 C) ≤ (r : ℝ) * frobSq C + (1 / (r : ℝ)) * ‖C.trace‖ ^ 2 := by
  obtain ⟨X,Y,hc,hg,ht⟩ := WBalance.rotate C hC
  have he := WPair.estimate hr (fun i a => X a i) (fun i a => Y a i) (Xᴴ * X) (C.trace / r)
    (fun _ _ => rfl) (fun i j => congrFun (congrFun hg.symm i) j) ht
  have hs : (∑ i, WPair.op (fun a => X a i) (fun a => Y a i)) = C :=
    (hc.trans (WBalance.decomp X Y)).symm
  have hf : frobSq C = frobSq (Xᴴ * X) := hc ▸ WPair.frob_gram X Y hg
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hn : (r : ℝ) * ‖C.trace / r‖ ^ 2 = (1 / (r : ℝ)) * ‖C.trace‖ ^ 2 := by
    rw [norm_div, Complex.norm_natCast]
    field_simp
  rw [hs, ← hf, hn, WPair.pair, WPair.hs_self, WPair.hs_self] at he
  exact he

end WMain

open Matrix WernerTwoCopy
open scoped Matrix ComplexOrder
noncomputable section
namespace WWitness

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma frob_trace (X : Matrix ι κ ℂ) :
    frobSq X = (Xᴴ * X).trace.re := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  rw [Finset.sum_comm]

private lemma trace_cs (X Y : Matrix ι κ ℂ) :
    ‖(X * Yᴴ).trace‖ ^ 2 ≤ frobSq X * frobSq Y := by
  calc
    _ = ‖∑ p : ι × κ, X p.1 p.2 * star (Y p.1 p.2)‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    _ ≤ (∑ p : ι × κ, ‖X p.1 p.2 * star (Y p.1 p.2)‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa only [Fintype.sum_prod_type, norm_mul, norm_star, frobSq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : ι × κ => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)

private lemma trace_re_sq (G : Matrix ι ι ℂ) :
    G.trace.re ^ 2 ≤ (Fintype.card ι : ℝ) * frobSq G := by
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, (G i i).re ^ 2 := by
      simpa [Matrix.trace, Complex.re_sum] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
          (fun i => (G i i).re)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        (G i i).re ^ 2 ≤ ‖G i i‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith [sq_nonneg (G i i).im]
        _ ≤ ∑ j, ‖G i j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖G i j‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)

theorem tr_le [DecidableEq ι] {r : ℕ} (C : Matrix ι ι ℂ) (hc : C.rank ≤ r) :
    ‖C.trace‖ ^ 2 ≤ (r : ℝ) * frobSq C := by
  obtain ⟨X, Y, hC, hg⟩ := WGram.factor C hc
  have he : frobSq C = frobSq (Xᴴ * X) := by
    rw [hC, frob_trace, frob_trace, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← hg, Matrix.mul_assoc]
  calc
    _ ≤ frobSq X * frobSq Y := hC ▸ trace_cs X Y
    _ = (Xᴴ * X).trace.re ^ 2 := by rw [frob_trace, frob_trace, ← hg, sq]
    _ ≤ _ := by rw [he]; simpa using trace_re_sq (Xᴴ * X)

private lemma two_entries [DecidableEq ι] (a b c d : ι) (h : a ≠ c) :
    let M := single a b (1 : ℂ) + single c d 1
    M.rank ≤ 2 ∧ frobSq M = 2 := by
  dsimp only
  constructor
  · refine le_trans (Matrix.rank_le_card_of_support_subset _ {a,c} ?_) (Finset.card_pair h).le
    rw [Function.support_subset_iff']
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    funext j
    simp [Ne.symm hi.1, Ne.symm hi.2]
  · rw [frob_trace, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_single_mul, Matrix.trace_single_mul]
    norm_num [Matrix.single_apply, h, h.symm]

theorem badOne (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (ha : α < -1 / 2) :
    ∃ C : Matrix (Fin d) (Fin d) ℂ, C.rank ≤ 2 ∧ frobSq C + α * ‖C.trace‖ ^ 2 < 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨h, e⟩ := two_entries i i j j hij
  refine ⟨_, h, ?_⟩
  rw [e, trace_add, trace_single_eq_same, trace_single_eq_same, Complex.sq_norm,
    Complex.normSq_apply]
  norm_num
  linarith

private lemma first_entry [DecidableEq ι] (a i j : ι) :
    tr1 (single (a,i) (a,j) (1 : ℂ)) = single i j 1 := by
  apply Matrix.ext
  intro x y
  unfold tr1
  rw [Fintype.sum_eq_single a]
  · simp [Matrix.single_apply]
  · intro b hb
    simp [Ne.symm hb]

private lemma second_entry [DecidableEq ι] (a i j : ι) (h : i ≠ j) :
    tr2 (single (a,i) (a,j) (1 : ℂ)) = 0 := by
  apply Matrix.ext
  intro x y
  unfold tr2
  rw [Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hi : i = b
  · simp [← hi, h.symm]
  · simp [hi]

/-- Tensor the rank-two diagonal witness with an off-diagonal matrix unit. -/
theorem badTwo (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (ha : α < -1 / 2) :
    ∃ C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, C.rank ≤ 2 ∧
      frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) + α ^ 2 * ‖C.trace‖ ^ 2 < 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by simp [i, j]
  let A := single (i,i) (i,j) (1 : ℂ)
  let B := single (j,i) (j,j) (1 : ℂ)
  have h₁ : tr1 (A + B) = single i j (1 : ℂ) + single i j 1 := by
    rw [show tr1 (A + B) = tr1 A + tr1 B by
      apply Matrix.ext
      intro x y
      simp only [tr1, Matrix.add_apply, Finset.sum_add_distrib]]
    exact congrArg₂ (· + ·) (first_entry i i j) (first_entry j i j)
  have h₂ : tr2 (A + B) = 0 := by
    rw [show tr2 (A + B) = tr2 A + tr2 B by
      apply Matrix.ext
      intro x y
      simp only [tr2, Matrix.add_apply, Finset.sum_add_distrib]]
    unfold A B
    rw [second_entry i i j hij, second_entry j i j hij, zero_add]
  have h₃ : (A + B).trace = 0 := by
    unfold A B
    rw [trace_add, trace_single_eq_of_ne _ _ _ (by simp [hij]),
      trace_single_eq_of_ne _ _ _ (by simp [hij]), zero_add]
  have h₄ : frobSq (single i j (1 : ℂ) + single i j 1) = 4 := by
    rw [frob_trace, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul]
    norm_num
  obtain ⟨h, e⟩ := two_entries (i,i) (i,j) (j,i) (j,j) (by simp [hij])
  refine ⟨A + B, h, ?_⟩
  rw [h₁, h₂, h₃, h₄, show frobSq (A + B) = 2 from e]
  simp [frobSq]
  linarith

end WWitness
end

open Matrix WernerTwoCopy
open scoped ComplexOrder

noncomputable section
namespace WCriterion

variable {d : ℕ}

abbrev Pair (d : ℕ) := Fin d × Fin d

def normal (d : ℕ) (α : ℝ) : ℝ := ((d : ℝ) ^ 2 + α * d)⁻¹

lemma normal_pos (hd : 2 ≤ d) {α : ℝ} (hα : -1 ≤ α) : 0 < normal d α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold normal
  apply inv_pos.mpr
  rw [sq, ← add_mul]
  exact mul_pos (by linarith) (by linarith)

def diagSum (f : Pair d → ℂ) : ℂ := ∑ i, f (i, i)

/-- The quadratic form of one partially transposed copy, in polarized form. -/
lemma pair (α : ℝ) (f g : Pair d → ℂ) :
    (∑ x, star (f x) * ∑ y, partialTransposeB (werner d α) x y * g y) =
    (normal d α : ℂ) * ((∑ x, star (f x) * g x) + α * (star (diagSum f) * diagSum g)) := by
  let s : Pair d → ℂ := fun x => if x.1 = x.2 then 1 else 0
  have hs (v : Pair d → ℂ) : ∑ x, s x * v x = diagSum v := by
    simp [s, Fintype.sum_prod_type, ite_mul, diagSum]
  have hM (x y : Pair d) : partialTransposeB (werner d α) x y =
      (normal d α : ℂ) * ((if x = y then 1 else 0) + α * (s x * s y)) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,e⟩
    simp only [partialTransposeB, werner, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, WernerTwoCopy.flip, Prod.mk.injEq, normal,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, s, eq_comm (a := e)]
    by_cases h : a = b <;> simp [h]
  have hact (x : Pair d) : (∑ y, partialTransposeB (werner d α) x y * g y) =
      (normal d α : ℂ) * (g x + α * (s x * diagSum g)) := by
    simp_rw [hM, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    simp [ite_mul, mul_assoc, ← Finset.mul_sum, hs]
  have hh (x : Pair d) : star (f x) * (∑ y, partialTransposeB (werner d α) x y * g y) =
      (normal d α : ℂ) * (star (f x) * g x + α * ((s x * star (f x)) * diagSum g)) := by
    rw [hact]
    ring
  have hs' : (∑ x, s x * star (f x)) = star (diagSum f) := by
    rw [hs]
    simp [diagSum, star_sum]
  simp_rw [hh, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs']

lemma star_square (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

/-- Contract the second copy before the first, retaining the trace terms. -/
private theorem two (α : ℝ) (v : Pair d → Pair d → ℂ) :
    let M := partialTransposeB (werner d α)
    let u := fun x => diagSum (v x)
    (∑ x, ∑ y, star (v x y) * ∑ z, ∑ w, M x z * M y w * v z w) =
      (normal d α : ℂ) ^ 2 *
        ((∑ x, ∑ y, star (v x y) * v x y) +
          α * ((∑ y, star (diagSum (fun x => v x y)) * diagSum (fun x => v x y)) +
            (∑ x, star (u x) * u x)) + (α : ℂ) ^ 2 * (star (diagSum u) * diagSum u)) := by
  intro M u
  let b := (normal d α : ℂ)
  have row (x : Pair d) :
      (∑ y, star (v x y) * ∑ z, ∑ w, M x z * M y w * v z w) =
      b * ((∑ y, star (v x y) * ∑ z, M x z * v z y) +
        α * (star (u x) * ∑ z, M x z * u z)) := by
    calc
      _ = ∑ z, M x z * (∑ y, star (v x y) * ∑ w, M y w * v z w) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = ∑ z, b * ((∑ y, star (v x y) * (M x z * v z y)) +
          α * (star (u x) * (M x z * u z))) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show (∑ y, star (v x y) * ∑ w, M y w * v z w) =
            b * ((∑ y, star (v x y) * v z y) + α * (star (u x) * u z))
          from pair α (v x) (v z)]
        have hz : (∑ y, star (v x y) * (M x z * v z y)) =
            M x z * ∑ y, star (v x y) * v z y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hz]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
  simp_rw [row, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ f : Pair d → ℂ, (∑ x, star (f x) * ∑ z, M x z * f z) =
    b * ((∑ x, star (f x) * f x) + α * (star (diagSum f) * diagSum f)) from
      fun f => pair α f f]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  dsimp [b]
  ring

def regroup (ψ : (Fin 2 → Pair d) → ℂ) : Matrix (Pair d) (Pair d) ℂ :=
  reindex (finTwoArrowEquiv _) (finTwoArrowEquiv _) (coeffMatrix ψ)

lemma rank_regroup (ψ : (Fin 2 → Pair d) → ℂ) :
    (regroup ψ).rank = (coeffMatrix ψ).rank := rank_reindex _ _ _

private lemma regroup_surjective (C : Matrix (Pair d) (Pair d) ℂ) :
    ∃ ψ, regroup ψ = C := by
  exact ⟨fun t => C ((t 0).1, (t 1).1) ((t 0).2, (t 1).2), rfl⟩

private lemma sum_two (f : (Fin 2 → Pair d) → ℂ) :
    ∑ t, f t = ∑ x : Pair d, ∑ y : Pair d, f ![x, y] := by
  rw [← (finTwoArrowEquiv (Pair d)).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- In regrouped coordinates the four contributions are the identity, the two
partial traces and the full trace. -/
theorem expectation (α : ℝ) (ψ : (Fin 2 → Pair d) → ℂ) :
    let C := regroup ψ
    (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 2 *ᵥ ψ)).re =
      normal d α ^ 2 * (frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) +
        α ^ 2 * ‖C.trace‖ ^ 2) := by
  intro C
  let v : Pair d → Pair d → ℂ := fun x y => ψ ![x, y]
  have hv (x y : Pair d) : v x y = C (x.1, y.1) (x.2, y.2) := by
    change ψ ![x, y] = ψ (fun k => (![x.1, y.1] k, ![x.2, y.2] k))
    congr 1
    funext k
    fin_cases k <;> rfl
  have h1 (y : Pair d) : diagSum (fun x => v x y) = tr1 C y.1 y.2 := by
    simp only [diagSum, tr1, hv]
  have h2 (x : Pair d) : diagSum (v x) = tr2 C x.1 x.2 := by
    simp only [diagSum, tr2, hv]
  have ht : diagSum (fun x => diagSum (v x)) = C.trace := by
    simp [diagSum, hv, Matrix.trace, Fintype.sum_prod_type]
  have hF : (∑ x, ∑ y, ‖v x y‖ ^ 2) = frobSq C := by
    unfold frobSq
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _)
    intro x
    rw [hv]
    rfl
  have h : (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 2 *ᵥ ψ)) =
      ((normal d α ^ 2 * (frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) +
        α ^ 2 * ‖C.trace‖ ^ 2) : ℝ) : ℂ) := by
    unfold Matrix.mulVec dotProduct
    simp only [Pi.star_apply, sum_two, kronPow, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0 := two α v
    dsimp only at h0
    rw [h0, ht]
    simp only [h1, h2, star_square, ← Complex.ofReal_sum, hF]
    simp only [Fintype.sum_prod_type, frobSq, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- The criterion before division by the magnitude of the Werner parameter. -/
theorem test (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    ¬ TwoCopyDistillable (werner d α) ↔
      ∀ C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, C.rank ≤ 2 →
        0 ≤ frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) + α ^ 2 * ‖C.trace‖ ^ 2 := by
  have hp := pow_pos (normal_pos hd hα1) 2
  simp only [TwoCopyDistillable, NCopyDistillable, not_exists, not_and, not_lt]
  constructor
  · intro h C hc
    obtain ⟨ψ, rfl⟩ := regroup_surjective C
    rw [rank_regroup] at hc
    have hh := h ψ hc
    rw [expectation] at hh
    exact nonneg_of_mul_nonneg_right hh hp
  · intro h ψ hc
    rw [expectation]
    apply mul_nonneg hp.le
    exact h (regroup ψ) (by rwa [rank_regroup])

end WCriterion
end

open Matrix WernerTwoCopy
open scoped ComplexOrder
namespace WEnd

/-- The two-copy test is nonnegative down to the sharp endpoint. -/
theorem two (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    ¬ TwoCopyDistillable (werner d α) ↔ -1 / 2 ≤ α := by
  rw [WCriterion.test d hd α hα1]
  constructor
  · intro h
    by_contra! ha
    obtain ⟨C, hc, hn⟩ := WWitness.badTwo d hd α ha
    exact hn.not_ge (h C hc)
  intro ha C hc
  by_cases h : 0 ≤ α
  · unfold frobSq
    positivity
  have hp := WMain.bound 2 (by decide) C hc
  have ht := WWitness.tr_le C hc
  norm_num at hp ht
  have hbr : 0 ≤ frobSq C + α * ‖C.trace‖ ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hα1 (sq_nonneg ‖C.trace‖)]
  calc
    0 ≤ (1 + 2 * α) * (frobSq C + α * ‖C.trace‖ ^ 2 / 2) :=
      mul_nonneg (by linarith) hbr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonpos_left hp (le_of_not_ge h)]

end WEnd

open Matrix WernerTwoCopy
open scoped ComplexOrder
noncomputable section

namespace WCriterion

variable {d : ℕ}

def regroupOne (ψ : (Fin 1 → Pair d) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  reindex (Equiv.funUnique _ _) (Equiv.funUnique _ _) (coeffMatrix ψ)

lemma rank_regroupOne (ψ : (Fin 1 → Pair d) → ℂ) :
    (regroupOne ψ).rank = (coeffMatrix ψ).rank := rank_reindex _ _ _

private lemma regroupOne_surjective (C : Matrix (Fin d) (Fin d) ℂ) :
    ∃ ψ, regroupOne ψ = C := by
  exact ⟨fun t => C (t 0).1 (t 0).2, rfl⟩

private lemma sum_one (f : (Fin 1 → Pair d) → ℂ) :
    ∑ t, f t = ∑ x : Pair d, f (fun _ => x) := by
  rw [← (Equiv.funUnique (Fin 1) (Pair d)).symm.sum_comp f]
  rfl

/-- The one-copy form contains only the identity and the full trace. -/
theorem expectationOne (α : ℝ) (ψ : (Fin 1 → Pair d) → ℂ) :
    let C := regroupOne ψ
    (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 1 *ᵥ ψ)).re =
      normal d α * (frobSq C + α * ‖C.trace‖ ^ 2) := by
  intro C
  let f : Pair d → ℂ := fun x => ψ (fun _ => x)
  have ht : diagSum f = C.trace := rfl
  have hF : ∑ x, ‖f x‖ ^ 2 = frobSq C := by
    rw [Fintype.sum_prod_type]
    rfl
  have h : (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 1 *ᵥ ψ)) =
      ((normal d α * (frobSq C + α * ‖C.trace‖ ^ 2) : ℝ) : ℂ) := by
    unfold Matrix.mulVec dotProduct
    simp only [Pi.star_apply, sum_one, kronPow, Fin.prod_univ_one]
    rw [pair α f f, ht]
    simp only [star_square, ← Complex.ofReal_sum, hF]
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
  rw [h, Complex.ofReal_re]

theorem testOne (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    ¬ OneCopyDistillable (werner d α) ↔
      ∀ C : Matrix (Fin d) (Fin d) ℂ, C.rank ≤ 2 →
        0 ≤ frobSq C + α * ‖C.trace‖ ^ 2 := by
  have hp := normal_pos hd hα1
  simp only [OneCopyDistillable, NCopyDistillable, not_exists, not_and, not_lt]
  constructor
  · intro h C hc
    obtain ⟨ψ, rfl⟩ := regroupOne_surjective C
    rw [rank_regroupOne] at hc
    have hh := h ψ hc
    rw [expectationOne] at hh
    exact nonneg_of_mul_nonneg_right hh hp
  · intro h ψ hc
    rw [expectationOne]
    apply mul_nonneg hp.le
    exact h (regroupOne ψ) (by rwa [rank_regroupOne])

end WCriterion
end

open Matrix WernerTwoCopy
open scoped ComplexOrder
namespace WEnd

/-- The trace bound and the two-entry diagonal witness give the one-copy threshold. -/
theorem one (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    ¬ OneCopyDistillable (werner d α) ↔ -1 / 2 ≤ α := by
  rw [WCriterion.testOne d hd α hα1]
  constructor
  · intro h
    by_contra! ha
    obtain ⟨C, hc, hn⟩ := WWitness.badOne d hd α ha
    exact hn.not_ge (h C hc)
  intro ha C hc
  have ht := WWitness.tr_le C hc
  norm_num at ht
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖C.trace‖)]

end WEnd

theorem solution (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    TwoCopyDistillable (werner d α) ↔ OneCopyDistillable (werner d α) := by
  have _ := hα2
  exact not_iff_not.mp ((WEnd.two d hd α hα1).trans (WEnd.one d hd α hα1).symm)
