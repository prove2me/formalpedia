-- Prove2me | solution 1 for NullConeGravity.ricci_flat_graviton_ghost_heat_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T08:24:25.186277+00:00
-- url     : https://prove2.me/submissions/a28dc289-04c5-4a5c-9e44-3b689ea760dd

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity
open scoped BigOperators Kronecker

noncomputable section

private abbrev Sq (ι : Type*) := Matrix ι ι ℝ

section TensorMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def factorSwap : Sq (ι × ι) :=
  Matrix.of fun p q => if p.swap = q then 1 else 0

private theorem swap_mul_entry (A : Sq (ι × ι)) (p q : ι × ι) :
    ((factorSwap : Sq (ι × ι)) * A) p q = A p.swap q := by
  simp [Matrix.mul_apply, factorSwap, ite_mul]

private theorem mul_swap_entry (A : Sq (ι × ι)) (p q : ι × ι) :
    (A * (factorSwap : Sq (ι × ι))) p q = A p q.swap := by
  have he (k : ι × ι) : k.swap = q ↔ q.swap = k := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h.symm
  simp [Matrix.mul_apply, factorSwap, he, mul_ite]

private theorem swap_square : (factorSwap : Sq (ι × ι)) * factorSwap = 1 := by
  ext p q
  rw [swap_mul_entry]
  simp [factorSwap, Matrix.one_apply]

private def symProjector : Sq (ι × ι) :=
  (1 / 2 : ℝ) • (1 + factorSwap)

private theorem projector_square : (symProjector : Sq (ι × ι)) * symProjector = symProjector := by
  have h : (factorSwap : Sq (ι × ι)) * symProjector = symProjector := by
    simp [symProjector, Matrix.mul_add, swap_square, add_comm]
  rw [symProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  change (1 / 2 : ℝ) • (symProjector + factorSwap * symProjector) = _
  rw [h]
  ext p q
  simp [symProjector, Matrix.smul_apply, Matrix.add_apply]
  ring

private theorem projector_fixed (v : ι × ι → ℝ) :
    (Matrix.mulVec (symProjector : Sq (ι × ι)) v = v) ↔ ∀ p, v p.swap = v p := by
  have h (p : ι × ι) : (Matrix.mulVec (factorSwap : Sq (ι × ι)) v) p = v p.swap := by
    simp [Matrix.mulVec, dotProduct, factorSwap, ite_mul]
  rw [symProjector, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro hf p
    have he := congrFun hf p
    change (1 / 2 : ℝ) * (v p + (Matrix.mulVec (factorSwap : Sq (ι × ι)) v) p) = v p at he
    rw [h] at he
    linarith
  · intro hv
    funext p
    change (1 / 2 : ℝ) * (v p + (Matrix.mulVec (factorSwap : Sq (ι × ι)) v) p) = v p
    rw [h, hv]
    ring

private theorem trace_swap_kron (A B : Sq ι) :
    Matrix.trace (factorSwap * (A ⊗ₖ B)) = Matrix.trace (A * B) := by
  rw [Matrix.trace_mul_comm A B]
  change (∑ p, ((factorSwap : Sq (ι × ι)) * (A ⊗ₖ B)) p p) = ∑ i, (B * A) i i
  simp_rw [swap_mul_entry]
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk, Matrix.kronecker_apply, Matrix.mul_apply]
  simp only [mul_comm]

private theorem trace_swap : Matrix.trace (factorSwap : Sq (ι × ι)) =
    (Fintype.card ι : ℝ) := by
  have he (i j : ι) : ((j, i) : ι × ι) = (i, j) ↔ i = j := by
    simp [Prod.mk.injEq, eq_comm]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, factorSwap, Matrix.of_apply,
    Prod.swap_prod_mk, he]
  simp

private theorem trace_projector_mul (A : Sq (ι × ι)) :
    Matrix.trace (symProjector * A) =
      (Matrix.trace A + Matrix.trace (factorSwap * A)) / 2 := by
  simp [symProjector, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
  ring

private theorem trace_projector : Matrix.trace (symProjector : Sq (ι × ι)) =
    ((Fintype.card ι : ℝ)^2 + (Fintype.card ι : ℝ)) / 2 := by
  rw [← Matrix.mul_one (symProjector : Sq (ι × ι)), trace_projector_mul]
  simp [trace_swap, Matrix.trace_one, Fintype.card_prod, pow_two]

private def tensorAction (W : Sq ι) : Sq (ι × ι) :=
  W ⊗ₖ (1 : Sq ι) + (1 : Sq ι) ⊗ₖ W

private theorem swap_tensorAction (W : Sq ι) :
    factorSwap * tensorAction W = tensorAction W * factorSwap := by
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  rw [swap_mul_entry, mul_swap_entry]
  simp only [tensorAction, Matrix.add_apply, Prod.swap_prod_mk, Matrix.kronecker_apply]
  ring

private theorem projector_tensorAction (W : Sq ι) :
    symProjector * tensorAction W = tensorAction W * symProjector := by
  simp [symProjector, Matrix.add_mul, Matrix.mul_add, swap_tensorAction]

private theorem trace_tensorAction_sq (W : Sq ι) :
    Matrix.trace (symProjector * (tensorAction W * tensorAction W)) =
      ((Fintype.card ι : ℝ) + 2) * Matrix.trace (W * W) + (Matrix.trace W)^2 := by
  have h : tensorAction W * tensorAction W =
      ((W * W) ⊗ₖ (1 : Sq ι) + W ⊗ₖ W) + (W ⊗ₖ W + (1 : Sq ι) ⊗ₖ (W * W)) := by
    unfold tensorAction
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [trace_projector_mul, h]
  simp [Matrix.trace_add, Matrix.mul_add, Matrix.trace_kronecker, trace_swap_kron,
    Matrix.trace_one]
  ring



private abbrev SymmetricFiber (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submodule ℝ ((ι × ι) → ℝ) :=
  LinearMap.range (symProjector : Sq (ι × ι)).mulVecLin

private theorem mem_symmetric_fiber (v : ι × ι → ℝ) :
    v ∈ SymmetricFiber ι ↔ ∀ p, v p.swap = v p := by
  constructor
  · rintro ⟨u, rfl⟩
    apply (projector_fixed ((symProjector : Sq (ι × ι)).mulVecLin u)).mp
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projector_square]
  · intro hv
    exact ⟨v, (projector_fixed v).mpr hv⟩

private def onSymmetricFiber (A : Sq (ι × ι)) :
    SymmetricFiber ι →ₗ[ℝ] SymmetricFiber ι :=
  (symProjector : Sq (ι × ι)).mulVecLin.rangeRestrict.comp
    (A.mulVecLin.comp (SymmetricFiber ι).subtype)

private theorem action_on_symmetric_fiber (A : Sq (ι × ι))
    (hc : symProjector * A = A * symProjector) (v : SymmetricFiber ι) :
    ((onSymmetricFiber A v : SymmetricFiber ι) : (ι × ι) → ℝ) = A.mulVec v := by
  change (symProjector : Sq (ι × ι)).mulVec (A.mulVec v) = _
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec]
  rw [(projector_fixed (v : (ι × ι) → ℝ)).mpr ((mem_symmetric_fiber _).mp v.property)]

private theorem trace_on_symmetric_fiber (A : Sq (ι × ι)) :
    LinearMap.trace ℝ (SymmetricFiber ι) (onSymmetricFiber A) =
      Matrix.trace (symProjector * A) := by
  let V := (ι × ι) → ℝ
  let U : Submodule ℝ V := SymmetricFiber ι
  let incl : U →ₗ[ℝ] V := U.subtype
  let proj : V →ₗ[ℝ] U := (symProjector : Sq (ι × ι)).mulVecLin.rangeRestrict.comp A.mulVecLin
  have h := DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.trace_comp_comm ℝ V U) incl) proj
  change LinearMap.trace ℝ V ((symProjector : Sq (ι × ι)).mulVecLin.comp A.mulVecLin) =
    LinearMap.trace ℝ U (onSymmetricFiber A) at h
  rw [← Matrix.mulVecLin_mul] at h
  have hm : LinearMap.trace ℝ V (symProjector * A).mulVecLin = Matrix.trace (symProjector * A) := by
    change LinearMap.trace ℝ V (Matrix.toLin' (symProjector * A)) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (ι × ι)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  exact h.symm.trans hm

end TensorMatrices



section AlgebraicCurvature

variable {n : ℕ}

private abbrev contraction4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, F i j k l

private def curvatureSquare (R : RiemannTensor n) : ℝ :=
  contraction4 fun i j k l => (R.comp i j k l)^2

private theorem contraction_swap_middle (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (contraction4 fun i j k l => F i k j l) = contraction4 F := by
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

private theorem contraction_rotate_last (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (contraction4 fun i j k l => F i l j k) = contraction4 F := by
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin n) : (∑ k, ∑ l, F i l j k) = ∑ k, ∑ l, F i k j l :=
    Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

private def vectorCurvature (R : RiemannTensor n) (a b : Fin n) : Sq (Fin n) :=
  Matrix.of fun i j => R.comp a b i j

private def ricciEndomorphism (R : RiemannTensor n) : Sq (Fin n) :=
  Matrix.of fun i j => ∑ k, R.comp k i k j

private theorem vectorCurvature_trace (R : RiemannTensor n) (a b : Fin n) :
    Matrix.trace (vectorCurvature R a b) = 0 := by
  have h (i : Fin n) : R.comp a b i i = 0 := by linarith [R.skew_last a b i i]
  simp [Matrix.trace, Matrix.diag, vectorCurvature, h]

private theorem vectorCurvature_trace_sq (R : RiemannTensor n) (a b : Fin n) :
    Matrix.trace (vectorCurvature R a b * vectorCurvature R a b) =
      -(∑ i, ∑ j, (R.comp a b i j)^2) := by
  have h (i j : Fin n) :
      vectorCurvature R a b i j * vectorCurvature R a b j i = -(R.comp a b i j)^2 := by
    change R.comp a b i j * R.comp a b j i = _
    rw [R.skew_last a b j i]
    ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, h, Finset.sum_neg_distrib]

private theorem ghost_curvature_square (R : RiemannTensor n) :
    (∑ a, ∑ b, Matrix.trace (vectorCurvature R a b * vectorCurvature R a b)) =
      -curvatureSquare R := by
  simp_rw [vectorCurvature_trace_sq, Finset.sum_neg_distrib]
  rfl

private theorem graviton_curvature_square (R : RiemannTensor n) :
    (∑ a, ∑ b, LinearMap.trace ℝ (SymmetricFiber (Fin n))
      (onSymmetricFiber (tensorAction (vectorCurvature R a b) *
        tensorAction (vectorCurvature R a b)))) =
      -((n : ℝ) + 2) * curvatureSquare R := by
  simp_rw [trace_on_symmetric_fiber, trace_tensorAction_sq, vectorCurvature_trace]
  simp only [Fintype.card_fin, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  simp_rw [← Finset.mul_sum]
  rw [ghost_curvature_square]
  ring

private def gravitonEndomorphism (R : RiemannTensor n) : Sq (Fin n × Fin n) :=
  Matrix.of fun p q => R.comp p.1 q.1 p.2 q.2 + R.comp p.1 q.2 p.2 q.1

private theorem endomorphism_row_swap (R : RiemannTensor n) (p q : Fin n × Fin n) :
    gravitonEndomorphism R p.swap q = gravitonEndomorphism R p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  change R.comp j k i l + R.comp j l i k = R.comp i k j l + R.comp i l j k
  rw [R.pair_symm j k i l, R.pair_symm j l i k, add_comm]

private theorem endomorphism_col_swap (R : RiemannTensor n) (p q : Fin n × Fin n) :
    gravitonEndomorphism R p q.swap = gravitonEndomorphism R p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  change R.comp i l j k + R.comp i k j l = R.comp i k j l + R.comp i l j k
  exact add_comm _ _

private theorem skew_pairs (R : RiemannTensor n) (i j k l : Fin n) :
    R.comp j i l k = R.comp i j k l := by
  calc
    R.comp j i l k = R.comp l k j i := R.pair_symm ..
    _ = -R.comp l k i j := R.skew_last ..
    _ = -R.comp i j l k := by rw [R.pair_symm l k i j]
    _ = R.comp i j k l := by rw [R.skew_last i j l k, neg_neg]

private theorem endomorphism_transpose (R : RiemannTensor n) (p q : Fin n × Fin n) :
    gravitonEndomorphism R q p = gravitonEndomorphism R p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  change R.comp k i l j + R.comp k j l i = R.comp i k j l + R.comp i l j k
  rw [skew_pairs R i k j l, skew_pairs R j k i l, R.pair_symm j k i l]

private theorem project_endomorphism_left (R : RiemannTensor n) :
    symProjector * gravitonEndomorphism R = gravitonEndomorphism R := by
  ext p q
  rw [symProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, swap_mul_entry, endomorphism_row_swap]
  ring

private theorem project_endomorphism_right (R : RiemannTensor n) :
    gravitonEndomorphism R * symProjector = gravitonEndomorphism R := by
  ext p q
  rw [symProjector, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.smul_apply, Matrix.add_apply, mul_swap_entry, endomorphism_col_swap]
  ring

private theorem graviton_endomorphism_action (R : RiemannTensor n)
    (v : Fin n × Fin n → ℝ) (hv : ∀ p, v p.swap = v p) (p : Fin n × Fin n) :
    (gravitonEndomorphism R).mulVec v p =
      2 * ∑ q : Fin n × Fin n, R.comp p.1 q.1 p.2 q.2 * v q := by
  have hs : (∑ q : Fin n × Fin n, R.comp p.1 q.2 p.2 q.1 * v q) =
      ∑ q : Fin n × Fin n, R.comp p.1 q.1 p.2 q.2 * v q := by
    simpa [hv] using (Equiv.prodComm (Fin n) (Fin n)).sum_comp
      (fun q => R.comp p.1 q.1 p.2 q.2 * v q)
  change (∑ q : Fin n × Fin n, (R.comp p.1 q.1 p.2 q.2 + R.comp p.1 q.2 p.2 q.1) * v q) = _
  simp_rw [add_mul, Finset.sum_add_distrib, hs]
  ring

private theorem bianchi_difference (R : RiemannTensor n) (i j k l : Fin n) :
    R.comp i k j l - R.comp i l j k = R.comp i j k l := by
  have h := R.bianchi i k j l
  rw [R.skew_last i j l k, R.skew_last i l k j] at h
  linarith

private theorem graviton_endomorphism_square (R : RiemannTensor n) :
    LinearMap.trace ℝ (SymmetricFiber (Fin n))
      (onSymmetricFiber (gravitonEndomorphism R * gravitonEndomorphism R)) =
      3 * curvatureSquare R := by
  have hm (p q : Fin n × Fin n) : gravitonEndomorphism R p q * gravitonEndomorphism R q p =
      (gravitonEndomorphism R p q)^2 := by
    rw [endomorphism_transpose R p q, pow_two]
  have hb (i j k l : Fin n) :
      (R.comp i k j l + R.comp i l j k)^2 =
        2 * (R.comp i k j l)^2 + 2 * (R.comp i l j k)^2 - (R.comp i j k l)^2 := by
    calc
      _ = 2 * (R.comp i k j l)^2 + 2 * (R.comp i l j k)^2 -
          (R.comp i k j l - R.comp i l j k)^2 := by ring
      _ = _ := by rw [bianchi_difference]
  rw [trace_on_symmetric_fiber, ← mul_assoc, project_endomorphism_left]
  calc
    _ = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (gravitonEndomorphism R p q)^2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hm]
    _ = contraction4 (fun i j k l =>
          2 * (R.comp i k j l)^2 + 2 * (R.comp i l j k)^2 - (R.comp i j k l)^2) := by
      simp only [Fintype.sum_prod_type, gravitonEndomorphism, Matrix.of_apply, hb]
    _ = 2 * contraction4 (fun i j k l => (R.comp i k j l)^2) +
        2 * contraction4 (fun i j k l => (R.comp i l j k)^2) - curvatureSquare R := by
      simp only [contraction4, curvatureSquare, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [contraction_swap_middle (fun i j k l => (R.comp i j k l)^2),
        contraction_rotate_last (fun i j k l => (R.comp i j k l)^2)]
      unfold curvatureSquare
      ring

end AlgebraicCurvature



private theorem on_symmetric_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    onSymmetricFiber (1 : Sq (ι × ι)) = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (symProjector : Sq (ι × ι)).mulVec ((1 : Sq (ι × ι)).mulVec v) = v
  rw [Matrix.one_mulVec, (projector_fixed (v : (ι × ι) → ℝ)).mpr
    ((mem_symmetric_fiber _).mp v.property)]

/-- Ricci-flat local Seeley–DeWitt coefficient for one symmetric graviton
and a Faddeev–Popov vector ghost pair in four Euclidean dimensions. -/
theorem solution (R : RiemannTensor 4)
    (hRicci : ∀ i j, (∑ k : Fin 4, R.comp k i k j) = 0) :
    let V := Fin 4
    let VV := V × V
    let swap : Matrix VV VV ℝ := Matrix.of fun p q => if p.swap = q then 1 else 0
    let proj : Matrix VV VV ℝ := (1 / 2 : ℝ) • (1 + swap)
    let Sym := LinearMap.range proj.mulVecLin
    let restrict := fun A : Matrix VV VV ℝ =>
      proj.mulVecLin.rangeRestrict.comp (A.mulVecLin.comp Sym.subtype)
    let curvature := ∑ i, ∑ j, ∑ k, ∑ l, (R.comp i j k l)^2
    let omegaV := fun a b : V => Matrix.of fun i j => R.comp a b i j
    let omegaS := fun a b => omegaV a b ⊗ₖ (1 : Matrix V V ℝ) +
      (1 : Matrix V V ℝ) ⊗ₖ omegaV a b
    let endV : Matrix V V ℝ := Matrix.of fun i j => ∑ k, R.comp k i k j
    let endS : Matrix VV VV ℝ :=
      Matrix.of fun p q => R.comp p.1 q.1 p.2 q.2 + R.comp p.1 q.2 p.2 q.1
    let trEV := Matrix.trace (endV * endV)
    let trES := LinearMap.trace ℝ Sym (restrict (endS * endS))
    let trCurvV := ∑ a, ∑ b, Matrix.trace (omegaV a b * omegaV a b)
    let trCurvS := ∑ a, ∑ b,
      LinearMap.trace ℝ Sym (restrict (omegaS a b * omegaS a b))
    let heatV := (2 * curvature * Matrix.trace (1 : Matrix V V ℝ) +
      180 * trEV + 30 * trCurvV) / 360
    let heatS := (2 * curvature * LinearMap.trace ℝ Sym (1 : Sym →ₗ[ℝ] Sym) +
      180 * trES + 30 * trCurvS) / 360
    (∀ v : VV → ℝ, v ∈ Sym ↔ ∀ p, v p.swap = v p) ∧
    LinearMap.trace ℝ Sym (1 : Sym →ₗ[ℝ] Sym) = 10 ∧
    Matrix.trace (1 : Matrix V V ℝ) = 4 ∧
    (∀ a b, proj * omegaS a b = omegaS a b * proj) ∧
    (∀ (v : Sym) (p : VV), ((restrict endS v : Sym) : VV → ℝ) p =
      2 * ∑ q : VV, R.comp p.1 q.1 p.2 q.2 * (v : VV → ℝ) q) ∧
    trEV = 0 ∧ trES = 3 * curvature ∧
    trCurvV = -curvature ∧ trCurvS = -6 * curvature ∧
    heatS = (19 / 18 : ℝ) * curvature ∧ heatV = -(11 / 180 : ℝ) * curvature ∧
    (heatS - 2 * heatV) / (4 * Real.pi)^2 = (53 / (45 * (4 * Real.pi)^2)) * curvature := by
  intro V VV swap proj Sym restrict curvature omegaV omegaS endV endS
    trEV trES trCurvV trCurvS heatV heatS
  have hIS : LinearMap.trace ℝ Sym (1 : Sym →ₗ[ℝ] Sym) = 10 := by
    change LinearMap.trace ℝ (SymmetricFiber (Fin 4)) 1 = _
    rw [← on_symmetric_one, trace_on_symmetric_fiber, Matrix.mul_one, trace_projector]
    norm_num
  have hIV : Matrix.trace (1 : Matrix V V ℝ) = 4 := by
    change Matrix.trace (1 : Sq (Fin 4)) = _
    norm_num [Matrix.trace_one]
  have hEV : trEV = 0 := by
    have hz : endV = 0 := by
      ext i j
      exact hRicci i j
    dsimp only [trEV]
    rw [hz]
    simp
  have hES : trES = 3 * curvature := graviton_endomorphism_square R
  have hCurvV : trCurvV = -curvature := ghost_curvature_square R
  have hCurvS : trCurvS = -6 * curvature := by
    change (∑ a, ∑ b, LinearMap.trace ℝ (SymmetricFiber (Fin 4))
      (onSymmetricFiber (tensorAction (vectorCurvature R a b) *
        tensorAction (vectorCurvature R a b)))) = _
    rw [graviton_curvature_square]
    norm_num
    rfl
  have hs : heatS = (19 / 18 : ℝ) * curvature := by
    dsimp only [heatS]
    rw [hIS, hES, hCurvS]
    ring
  have hv : heatV = -(11 / 180 : ℝ) * curvature := by
    dsimp only [heatV]
    rw [hIV, hEV, hCurvV]
    ring
  refine ⟨mem_symmetric_fiber, hIS, hIV,
    fun a b => projector_tensorAction (vectorCurvature R a b), ?_,
    hEV, hES, hCurvV, hCurvS, hs, hv, ?_⟩
  · intro v p
    have hmem := (mem_symmetric_fiber (v : VV → ℝ)).mp v.property
    have hcomm : symProjector * gravitonEndomorphism R = gravitonEndomorphism R * symProjector := by
      rw [project_endomorphism_left, project_endomorphism_right]
    have h := action_on_symmetric_fiber (gravitonEndomorphism R) hcomm v
    apply Eq.trans (congrFun h p)
    exact graviton_endomorphism_action R v hmem p
  · rw [hs, hv]
    ring

#print axioms solution

