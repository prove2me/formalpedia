-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:20.266681+00:00
-- url     : https://prove2.me/submissions/d3f669eb-e342-4f4f-9d2d-4198c67c442f

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_87.hex_72.Thm_QuantumCycleColoring_FourColor_lemma_4_7

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.L49

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Three copies `(A₁B₁)(A₂B₂)(A₃B₃)` of the bipartite register. -/
abbrev I3 (d : Type) := (d × d) × ((d × d) × (d × d))

/-- `Φ = Ψ ⊗ Ψ ⊗ Ψ`. -/
def phi3 (Ψ : d × d → ℂ) : I3 d → ℂ := fun p => Ψ p.1 * (Ψ p.2.1 * Ψ p.2.2)

/-- `T = I_{A₁} ⊗ P_{B₁A₂} ⊗ P_{B₂A₃} ⊗ I_{B₃}`. -/
def T3 (P : Matrix (d × d) (d × d) ℂ) : Matrix (I3 d) (I3 d) ℂ := Matrix.of fun p p' =>
  (if p.1.1 = p'.1.1 then (1 : ℂ) else 0) * P (p.1.2, p.2.1.1) (p'.1.2, p'.2.1.1) *
    P (p.2.1.2, p.2.2.1) (p'.2.1.2, p'.2.2.1) * (if p.2.2.2 = p'.2.2.2 then 1 else 0)

/-- The regrouping of the six registers as `A₁ ⊗ (B₁A₂) ⊗ (B₂A₃) ⊗ B₃`. -/
def eq6 (d : Type) : I3 d ≃ d × ((d × d) × ((d × d) × d)) where
  toFun p := (p.1.1, ((p.1.2, p.2.1.1), ((p.2.1.2, p.2.2.1), p.2.2.2)))
  invFun q := ((q.1, q.2.1.1), ((q.2.1.2, q.2.2.1.1), (q.2.2.1.2, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma T3_eq (P : Matrix (d × d) (d × d) ℂ) :
    T3 P = ((1 : Matrix d d ℂ) ⊗ₖ (P ⊗ₖ (P ⊗ₖ (1 : Matrix d d ℂ)))).submatrix (eq6 d) (eq6 d) := by
  ext p p'
  simp only [T3, Matrix.of_apply, eq6, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  ring

lemma T3_psd (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) : (T3 P).PosSemidef := by
  rw [T3_eq, posSemidef_submatrix_equiv]
  exact PosSemidef.one.kronecker (hP.kronecker (hP.kronecker PosSemidef.one))

lemma one_sub_T3_psd (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef)
    (hPI : (1 - P).PosSemidef) : (1 - T3 P).PosSemidef := by
  have h1 : (1 : Matrix (I3 d) (I3 d) ℂ) =
      ((1 : Matrix d d ℂ) ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ
        ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix d d ℂ)))).submatrix (eq6 d) (eq6 d) := by
    rw [one_kronecker_one, one_kronecker_one, one_kronecker_one, submatrix_one_equiv]
  set K := (1 : Matrix d d ℂ) ⊗ₖ (P ⊗ₖ (P ⊗ₖ (1 : Matrix d d ℂ))) with hK
  set A := (1 : Matrix d d ℂ) ⊗ₖ ((1 - P) ⊗ₖ
    ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix d d ℂ))) with hA
  set B := (1 : Matrix d d ℂ) ⊗ₖ (P ⊗ₖ ((1 - P) ⊗ₖ (1 : Matrix d d ℂ))) with hB
  have hsum : A + B + K = (1 : Matrix d d ℂ) ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ
        ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix d d ℂ))) := by
    rw [hA, hB, hK, add_assoc, ← kronecker_add, ← kronecker_add, ← kronecker_add,
      ← add_kronecker, sub_add_cancel, ← add_kronecker, sub_add_cancel]
  have hdiff : 1 - T3 P = (A + B).submatrix (eq6 d) (eq6 d) := by
    rw [h1, ← hsum, T3_eq, ← hK]
    ext p p'
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.add_apply]
    ring
  rw [hdiff, posSemidef_submatrix_equiv]
  exact (PosSemidef.one.kronecker (hPI.kronecker (PosSemidef.one.kronecker PosSemidef.one))).add
    (PosSemidef.one.kronecker (hP.kronecker (hPI.kronecker PosSemidef.one)))


/-! ### Operator bound `‖T v‖ ≤ ‖v‖` for `0 ≤ T ≤ 1` -/

lemma lin_norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (hS : (1 - T).IsPositive) (v : E) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsymm := hT.isSymmetric
  have ha := hT.re_inner_nonneg_left (v - T v)
  have hb := hS.re_inner_nonneg_left (T v)
  have hc := hS.re_inner_nonneg_left v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, inner_sub_left,
    inner_sub_right] at ha hb hc
  have e1 : inner ℂ (T (T v)) v = inner ℂ (T v) (T v) := hsymm _ _
  have e2 : inner ℂ (T v) v = inner ℂ v (T v) := hsymm _ _
  rw [e1, e2] at ha
  rw [e2] at hc
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma op_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (hT : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin T v‖ ≤ ‖v‖ := by
  have hL : (Matrix.toEuclideanLin T).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hT
  have hS : (Matrix.toEuclideanLin (1 - T)).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hT1
  have h1 : Matrix.toEuclideanLin (1 - T) = 1 - Matrix.toEuclideanLin T := by
    rw [map_sub]
    congr 1
    ext w i
    simp [Matrix.toEuclideanLin_apply]
  rw [h1] at hS
  have := lin_norm_sq_le _ hL hS v
  nlinarith [norm_nonneg (Matrix.toEuclideanLin T v), norm_nonneg v]

/-! ### Norms of tensor products -/

/-- `u ⊗ v ⊗ w`. -/
def tens3 (u v w : d × d → ℂ) : I3 d → ℂ := fun p => u p.1 * (v p.2.1 * w p.2.2)

lemma norm_toLp_sq {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]

lemma sum_prod_mul {A B : Type} [Fintype A] [Fintype B] (F : A → ℝ) (G : B → ℝ) :
    ∑ p : A × B, F p.1 * G p.2 = (∑ a, F a) * (∑ b, G b) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma norm_tens3 (u v w : d × d → ℂ) :
    ‖(WithLp.toLp 2 (tens3 u v w) : EuclideanSpace ℂ (I3 d))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (d × d))‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (d × d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (d × d))‖ := by
  have h : ‖(WithLp.toLp 2 (tens3 u v w) : EuclideanSpace ℂ (I3 d))‖ ^ 2 =
      (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (d × d))‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (d × d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (d × d))‖) ^ 2 := by
    rw [mul_pow, mul_pow, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
    simp only [tens3, norm_mul, mul_pow]
    rw [sum_prod_mul (fun a => ‖u a‖ ^ 2) (fun q : (d × d) × (d × d) => ‖v q.1‖ ^ 2 * ‖w q.2‖ ^ 2),
      sum_prod_mul (fun a => ‖v a‖ ^ 2) (fun b => ‖w b‖ ^ 2)]
    ring
  have h1 := norm_nonneg (WithLp.toLp 2 (tens3 u v w) : EuclideanSpace ℂ (I3 d))
  have h2 : 0 ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (d × d))‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (d × d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (d × d))‖ := by positivity
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 (tens3 u v w) : EuclideanSpace ℂ (I3 d))‖ -
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (d × d))‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (d × d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (d × d))‖),
    sq_nonneg (‖(WithLp.toLp 2 (tens3 u v w) : EuclideanSpace ℂ (I3 d))‖ +
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (d × d))‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (d × d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (d × d))‖)]

lemma norm_vec (Λ : Matrix d d ℂ) :
    ‖(WithLp.toLp 2 (vecM (conjM Λ)) : EuclideanSpace ℂ (d × d))‖ = frobNorm Λ := by
  rw [EuclideanSpace.norm_eq, frobNorm]
  congr 1
  simp only [PiLp.toLp_apply, vecM, conjM, Matrix.map_apply, norm_star, Fintype.sum_prod_type]


/-! ### The energy as an expectation in the pure state `Ψ ⊗ Ψ ⊗ Ψ` -/

lemma sum_ite_cc {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

lemma sum10 {α : Type} [Fintype α] (f : α → α → α → α → α → α → α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, ∑ k, ∑ l, f a b c e g h i j k l) =
      ∑ t : α × α × α × α × α × α × α × α × α × α,
        f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
          t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- The re-indexing matching the two ten-fold sums. -/
def perm10 (α : Type) : (α × α × α × α × α × α × α × α × α × α) ≃
    (α × α × α × α × α × α × α × α × α × α) where
  toFun := fun ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ => (y9, y0, y1, y2, y3, y8, y4, y5, y6, y7)
  invFun := fun ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ => (x1, x2, x3, x4, x6, x7, x8, x9, x5, x0)
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => rfl

lemma trace_eq_form (P : Matrix (d × d) (d × d) ℂ) (Ψ : d × d → ℂ) :
    Matrix.trace ((P ⊗ₖ P) * Matrix.reindex (regAssoc d) (regAssoc d)
      ((ptraceA (ketBra Ψ) ⊗ₖ ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) =
      ∑ p : I3 d, ∑ p' : I3 d, star (phi3 Ψ p) * T3 P p p' * phi3 Ψ p' := by
  conv_lhs => simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, regAssoc,
    Equiv.coe_fn_symm_mk, ketBra, Matrix.vecMulVec_apply, ptraceA, ptraceB, Finset.sum_mul,
    Finset.mul_sum, Pi.star_apply]
  conv_rhs => simp only [phi3, T3, Matrix.of_apply, Fintype.sum_prod_type, star_mul', mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_cc, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum10, sum10]
  refine Fintype.sum_equiv (perm10 d) _ _ (fun t => ?_)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := t
  simp only [perm10, Equiv.coe_fn_mk]
  ring

lemma energy_inner (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef)
    (hPI : (1 - P).PosSemidef) (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    energy Λ P = RCLike.re (inner ℂ
      (WithLp.toLp 2 (phi3 (vecM (conjM Λ))) : EuclideanSpace ℂ (I3 d))
      (Matrix.toEuclideanLin (T3 P) (WithLp.toLp 2 (phi3 (vecM (conjM Λ)))))) := by
  obtain ⟨-, h47⟩ := QuantumCycleColoring.FourColor.lemma_4_7 P hP hPI Λ hΛ hΛF
  have hin : ∀ f : I3 d → ℂ, inner ℂ (WithLp.toLp 2 f : EuclideanSpace ℂ (I3 d))
      (Matrix.toEuclideanLin (T3 P) (WithLp.toLp 2 f)) =
        ∑ p, ∑ p', star (f p) * T3 P p p' * f p' := by
    intro f
    simp [PiLp.inner_apply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hin, ← trace_eq_form, ← h47]
  simp

end QuantumCycleColoring.FourColor.L49

open QuantumCycleColoring.FourColor.L49

/-- Lemma 4.9, p.25 (Gur–Li, STOC 2027 #515). For PSD `P` with `0 ⪯ P ⪯ I` and PSD
`Λ, Λ'` with `‖Λ‖_F = ‖Λ'‖_F = 1`, `|E_Λ(P) − E_Λ'(P)| ≤ 6 ‖Λ − Λ'‖_F`. -/
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ Λ' : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛ' : Λ'.PosSemidef)
    (hΛF : frobNorm Λ = 1) (hΛF' : frobNorm Λ' = 1) :
    |energy Λ P - energy Λ' P| ≤ 6 * frobNorm (Λ - Λ') := by
  rw [energy_inner P hP hPI Λ hΛ hΛF, energy_inner P hP hPI Λ' hΛ' hΛF']
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨ
  set Ψ' : d × d → ℂ := vecM (conjM Λ') with hΨ'
  set Φ : EuclideanSpace ℂ (I3 d) := WithLp.toLp 2 (phi3 Ψ) with hΦ
  set Φ' : EuclideanSpace ℂ (I3 d) := WithLp.toLp 2 (phi3 Ψ') with hΦ'
  set L := Matrix.toEuclideanLin (T3 P) with hLdef
  have hL : ∀ v, ‖L v‖ ≤ ‖v‖ := op_bound (T3 P) (T3_psd P hP) (one_sub_T3_psd P hP hPI)
  have hnΨ : ‖(WithLp.toLp 2 Ψ : EuclideanSpace ℂ (d × d))‖ = 1 := by
    rw [hΨ, norm_vec, hΛF]
  have hnΨ' : ‖(WithLp.toLp 2 Ψ' : EuclideanSpace ℂ (d × d))‖ = 1 := by
    rw [hΨ', norm_vec, hΛF']
  have hnΦ : ‖Φ‖ = 1 := by
    rw [hΦ, show phi3 Ψ = tens3 Ψ Ψ Ψ from rfl, norm_tens3, hnΨ]
    ring
  have hnΦ' : ‖Φ'‖ = 1 := by
    rw [hΦ', show phi3 Ψ' = tens3 Ψ' Ψ' Ψ' from rfl, norm_tens3, hnΨ']
    ring
  have hsub : Ψ - Ψ' = vecM (conjM (Λ - Λ')) := by
    funext p
    simp [hΨ, hΨ', vecM, conjM]
  have hnd : ‖(WithLp.toLp 2 (Ψ - Ψ') : EuclideanSpace ℂ (d × d))‖ = frobNorm (Λ - Λ') := by
    rw [hsub, norm_vec]
  have hdec : Φ - Φ' = (WithLp.toLp 2 (tens3 (Ψ - Ψ') Ψ Ψ) : EuclideanSpace ℂ (I3 d)) +
      WithLp.toLp 2 (tens3 Ψ' (Ψ - Ψ') Ψ) + WithLp.toLp 2 (tens3 Ψ' Ψ' (Ψ - Ψ')) := by
    rw [hΦ, hΦ', ← WithLp.toLp_sub, ← WithLp.toLp_add, ← WithLp.toLp_add]
    congr 1
    funext p
    simp only [phi3, tens3, Pi.sub_apply, Pi.add_apply]
    ring
  have hdiff : ‖Φ - Φ'‖ ≤ 3 * frobNorm (Λ - Λ') := by
    rw [hdec]
    calc ‖(WithLp.toLp 2 (tens3 (Ψ - Ψ') Ψ Ψ) : EuclideanSpace ℂ (I3 d)) +
          WithLp.toLp 2 (tens3 Ψ' (Ψ - Ψ') Ψ) + WithLp.toLp 2 (tens3 Ψ' Ψ' (Ψ - Ψ'))‖
        ≤ ‖(WithLp.toLp 2 (tens3 (Ψ - Ψ') Ψ Ψ) : EuclideanSpace ℂ (I3 d))‖ +
          ‖(WithLp.toLp 2 (tens3 Ψ' (Ψ - Ψ') Ψ) : EuclideanSpace ℂ (I3 d))‖ +
          ‖(WithLp.toLp 2 (tens3 Ψ' Ψ' (Ψ - Ψ')) : EuclideanSpace ℂ (I3 d))‖ :=
          norm_add₃_le
      _ = 3 * frobNorm (Λ - Λ') := by
          rw [norm_tens3, norm_tens3, norm_tens3, hnΨ, hnΨ', hnd]
          ring
  have key : inner ℂ Φ (L Φ) - inner ℂ Φ' (L Φ') =
      inner ℂ (Φ - Φ') (L Φ) + inner ℂ Φ' (L (Φ - Φ')) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have h1 : ‖inner ℂ (Φ - Φ') (L Φ)‖ ≤ ‖Φ - Φ'‖ := by
    calc ‖inner ℂ (Φ - Φ') (L Φ)‖ ≤ ‖Φ - Φ'‖ * ‖L Φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖Φ - Φ'‖ * 1 := by
          gcongr
          calc ‖L Φ‖ ≤ ‖Φ‖ := hL Φ
            _ = 1 := hnΦ
      _ = ‖Φ - Φ'‖ := mul_one _
  have h2 : ‖inner ℂ Φ' (L (Φ - Φ'))‖ ≤ ‖Φ - Φ'‖ := by
    calc ‖inner ℂ Φ' (L (Φ - Φ'))‖ ≤ ‖Φ'‖ * ‖L (Φ - Φ')‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖Φ - Φ'‖ := by
          rw [hnΦ']
          gcongr
          exact hL _
      _ = ‖Φ - Φ'‖ := one_mul _
  calc |RCLike.re (inner ℂ Φ (L Φ)) - RCLike.re (inner ℂ Φ' (L Φ'))|
      = |RCLike.re (inner ℂ (Φ - Φ') (L Φ) + inner ℂ Φ' (L (Φ - Φ')))| := by
        rw [← key, map_sub]
    _ ≤ ‖inner ℂ (Φ - Φ') (L Φ) + inner ℂ Φ' (L (Φ - Φ'))‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖inner ℂ (Φ - Φ') (L Φ)‖ + ‖inner ℂ Φ' (L (Φ - Φ'))‖ := norm_add_le _ _
    _ ≤ ‖Φ - Φ'‖ + ‖Φ - Φ'‖ := add_le_add h1 h2
    _ ≤ 6 * frobNorm (Λ - Λ') := by linarith
