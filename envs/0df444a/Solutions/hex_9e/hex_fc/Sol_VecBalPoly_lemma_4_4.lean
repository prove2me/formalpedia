-- Prove2me | solution 1 for VecBalPoly.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:14:21.192161+00:00
-- url     : https://prove2.me/submissions/0b5341df-e42b-4fb1-90e2-8a07d1331fc7

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace VecBalPoly

open Matrix

/-- **Lemma 4.4 (restricted trace lemma).**
Guo, Fang, Lu, *Vector Balancing in Polynomial Time*, arXiv:2609.23540 (held file sha256
b777ade4…), Lemma 4.4, p.10 (PDF p.11): "Let S ⪰ 0 and let D ⪰ 0 be diagonal on ℝ^s. Suppose
Sjj ≤ ρDjj for every j, where ρ ≥ 0. Every subspace H ⊆ ℝ^s with dim H > ρs contains a nonzero
vector h with hᵀ(S − D)h ≤ 0."

**Formalization Note** `D = diag(δ)` with `δ ≥ 0` is a positive semidefinite diagonal
matrix. -/
theorem _root_.solution :
    ∀ (s : ℕ) (S : Matrix (Fin s) (Fin s) ℝ) (δ : Fin s → ℝ) (ρ : ℝ), S.PosSemidef →
      (∀ j, 0 ≤ δ j) → 0 ≤ ρ → (∀ j, S j j ≤ ρ * δ j) →
      ∀ H : Submodule ℝ (Fin s → ℝ), ρ * s < (Module.finrank ℝ H : ℝ) →
        ∃ h ∈ H, h ≠ 0 ∧ h ⬝ᵥ ((S - Matrix.diagonal δ) *ᵥ h) ≤ 0  := by
  classical
  intro s S δ ρ hS hδ hρ hdiag H hdim
  set e : Fin s → ℝ := fun j => if 0 < δ j then (Real.sqrt (δ j))⁻¹ else 0 with he
  set rt : Fin s → ℝ := fun j => Real.sqrt (δ j) with hrt
  set T : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal e * S * Matrix.diagonal e with hT
  have Tps : T.PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same (Matrix.diagonal e)
    rwa [Matrix.diagonal_conjTranspose, star_trivial] at h
  have Tent : ∀ i j, T i j = e i * S i j * e j := by
    intro i j
    rw [hT, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have zrow : ∀ i j, ¬ 0 < δ i → S i j = 0 := by
    intro i j hi
    have d0 : δ i = 0 := le_antisymm (not_lt.1 hi) (hδ i)
    have sii : S i i = 0 := by
      refine le_antisymm ?_ hS.diag_nonneg
      have := hdiag i
      rwa [d0, mul_zero] at this
    have q : star (Pi.single i (1:ℝ)) ⬝ᵥ (S *ᵥ Pi.single i 1) = 0 := by
      rw [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct]
      exact sii
    have h := (hS.dotProduct_mulVec_zero_iff _).1 q
    rw [Matrix.mulVec_single_one] at h
    have hj := congrFun h j
    have sym : S i j = S j i := by
      have := congrFun (congrFun hS.1.eq i) j
      rw [Matrix.conjTranspose_apply, star_trivial] at this
      exact this.symm
    rw [sym]
    exact hj
  have sym : ∀ i j, S i j = S j i := by
    intro i j
    have := congrFun (congrFun hS.1.eq i) j
    rw [Matrix.conjTranspose_apply, star_trivial] at this
    exact this.symm
  have re : ∀ j, rt j * e j = if 0 < δ j then 1 else 0 := by
    intro j
    simp only [hrt, he]
    split_ifs with h
    · exact mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne'
    · rw [mul_zero]
  have back : ∀ i j, rt i * T i j * rt j = S i j := by
    intro i j
    have : rt i * T i j * rt j = (rt i * e i) * S i j * (rt j * e j) := by rw [Tent]; ring
    rw [this, re, re]
    by_cases hi : 0 < δ i
    · by_cases hj : 0 < δ j
      · rw [if_pos hi, if_pos hj, one_mul, mul_one]
      · rw [if_neg hj, mul_zero, sym, zrow j i hj]
    · rw [if_neg hi, zero_mul, zero_mul, zrow i j hi]
  have trT : T.trace ≤ ρ * s := by
    unfold Matrix.trace
    have : ∀ j ∈ (Finset.univ : Finset (Fin s)), Matrix.diag T j ≤ ρ := by
      intro j _
      show T j j ≤ ρ
      rw [Tent]
      simp only [he]
      split_ifs with h
      · have sp := Real.sqrt_pos.2 h
        have : (Real.sqrt (δ j))⁻¹ * S j j * (Real.sqrt (δ j))⁻¹ = S j j / δ j := by
          rw [div_eq_mul_inv]
          conv_rhs => rw [← Real.mul_self_sqrt h.le, mul_inv]
          ring
        rw [this, div_le_iff₀ h]
        exact hdiag j
      · rw [zero_mul, zero_mul]; exact hρ
    have h := Finset.sum_le_sum this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h
    exact h
  have hH := Tps.1
  set ev := hH.eigenvalues with hev
  set b := hH.eigenvectorBasis with hb
  have ev0 : ∀ i, 0 ≤ ev i := fun i => Tps.eigenvalues_nonneg i
  set Big : Finset (Fin s) := Finset.univ.filter (fun i => 1 ≤ ev i) with hBig
  have card : (Big.card : ℝ) ≤ ρ * s := by
    have tr : T.trace = ∑ i, ev i := by
      have := hH.trace_eq_sum_eigenvalues
      simpa using this
    have h1 : (Big.card : ℝ) ≤ ∑ i ∈ Big, ev i := by
      have h := Finset.sum_le_sum (s := Big) (f := fun _ => (1:ℝ)) (g := ev) (fun i hi => (Finset.mem_filter.1 hi).2)
      simpa using h
    have h2 : ∑ i ∈ Big, ev i ≤ ∑ i, ev i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ev0 i)
    linarith
  have lt : Big.card < Module.finrank ℝ H := by
    exact_mod_cast lt_of_le_of_lt card hdim
  let L : H →ₗ[ℝ] (Big → ℝ) :=
    { toFun := fun h => fun i => (b i.1).ofLp ⬝ᵥ (fun j => rt j * (h.1 j))
      map_add' := fun x y => by
        funext i
        show _ = (b i.1).ofLp ⬝ᵥ (fun j => rt j * (x.1 j)) + (b i.1).ofLp ⬝ᵥ (fun j => rt j * (y.1 j))
        rw [← dotProduct_add]
        congr 1; funext j
        show rt j * (x.1 j + y.1 j) = _
        simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext i
        show _ = c • ((b i.1).ofLp ⬝ᵥ (fun j => rt j * (x.1 j)))
        rw [← dotProduct_smul]
        congr 1; funext j
        show rt j * (c * x.1 j) = c * (rt j * x.1 j)
        ring }
  have ker : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact lt
  obtain ⟨h, hk, hne⟩ := (Submodule.ne_bot_iff _).1 ker
  refine ⟨h.1, h.2, fun hz => hne (Subtype.ext hz), ?_⟩
  set g : Fin s → ℝ := fun j => rt j * h.1 j with hg
  have orth : ∀ i ∈ Big, (b i).ofLp ⬝ᵥ g = 0 := by
    intro i hi
    exact congrFun (LinearMap.mem_ker.1 hk) ⟨i, hi⟩
  have quad : g ⬝ᵥ (T *ᵥ g) ≤ g ⬝ᵥ g := by
    set G : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 g with hG
    have inn : ∀ u v : EuclideanSpace ℝ (Fin s), inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
      intro u v
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    set TG : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (T *ᵥ g) with hTG
    have p1 : g ⬝ᵥ (T *ᵥ g) = ∑ i, inner ℝ G (b i) * inner ℝ (b i) TG := by
      rw [b.sum_inner_mul_inner, inn]
    have p2 : g ⬝ᵥ g = ∑ i, inner ℝ G (b i) * inner ℝ (b i) G := by
      rw [b.sum_inner_mul_inner, inn]
    have coef : ∀ i, inner ℝ (b i) TG = ev i * inner ℝ (b i) G := by
      intro i
      rw [inn, inn]
      show (b i).ofLp ⬝ᵥ (T *ᵥ g) = ev i * ((b i).ofLp ⬝ᵥ g)
      have eig : T *ᵥ (b i).ofLp = ev i • (b i).ofLp := hH.mulVec_eigenvectorBasis i
      have Tt : Tᵀ = T := by
        have := hH.eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Tt, eig, smul_dotProduct, smul_eq_mul]
    rw [p1, p2]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [coef, real_inner_comm G (b i)]
    by_cases hi : i ∈ Big
    · have : inner ℝ (b i) G = 0 := by rw [inn]; exact orth i hi
      have z : inner ℝ G (b i) = 0 := by rw [real_inner_comm]; exact this
      rw [z]; simp
    · have lt1 : ev i < 1 := by
        by_contra hc
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hc⟩)
      have sq := mul_self_nonneg (inner ℝ (b i) G)
      have := mul_le_mul_of_nonneg_right lt1.le sq
      nlinarith
  have e1 : h.1 ⬝ᵥ (S *ᵥ h.1) = g ⬝ᵥ (T *ᵥ g) := by
    unfold dotProduct Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show h.1 i * (S i j * h.1 j) = g i * (T i j * g j)
    rw [← back i j]
    simp only [hg]
    ring
  have e2 : h.1 ⬝ᵥ (Matrix.diagonal δ *ᵥ h.1) = g ⬝ᵥ g := by
    unfold dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_diagonal]
    simp only [hg, hrt]
    have := Real.mul_self_sqrt (hδ i)
    linear_combination (-(h.1 i * h.1 i)) * this
  rw [Matrix.sub_mulVec, dotProduct_sub, e1, e2]
  linarith


end VecBalPoly

