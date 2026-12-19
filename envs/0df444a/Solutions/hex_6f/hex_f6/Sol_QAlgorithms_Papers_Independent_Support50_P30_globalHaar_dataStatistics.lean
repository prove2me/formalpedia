-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.globalHaar_dataStatistics
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T19:41:59.048585+00:00
-- url     : https://prove2.me/submissions/919b19ba-747d-4775-9072-35ecd2c5ad0b

import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Support50.P30 MeasureTheory Filter Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

namespace Moment
open Matrix
def HermitianForm (b : Matrix I I ℂ → Matrix I I ℂ → ℂ) : Prop :=
  (∀ V W X, b (V + W) X = b V X + b W X) ∧
  (∀ a V W, b (a • V) W = conj a * b V W) ∧
  (∀ V W X, b V (W + X) = b V W + b V X) ∧
  (∀ a V W, b V (a • W) = a * b V W) ∧
  ∀ V W, b V W = conj (b W V)
namespace Invariant
open Matrix
abbrev Mat (I : Type) := Matrix I I ℂ
def mu (i j : I) : Mat I := single i j 1
variable {b : Mat I → Mat I → ℂ}
def Inv (b : Mat I → Mat I → ℂ) := ∀ (U : Matrix.unitaryGroup I ℂ) V W,
  b (U.val * V * U.valᴴ) (U.val * W * U.valᴴ) = b V W

lemma perm (h : Inv b) (p : Equiv.Perm I) (i j : I) :
    b (mu (p i) (p i)) (mu (p j) (p j)) = b (mu i i) (mu j j) := by
  let U : Mat I := Matrix.of fun x y => if p.symm x = y then 1 else 0
  have hu : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    ext x y
    simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,Matrix.one_apply,apply_ite,eq_comm]
  have he (k : I) : U * mu k k * Uᴴ = mu (p k) (p k) := by
    ext x y
    have g : k = p.symm x ↔ p k = x := by rw [Equiv.eq_symm_apply]
    have f : k = p.symm y ↔ p k = y := by rw [Equiv.eq_symm_apply]
    have act (B : Mat I) : (U * B * Uᴴ) x y = B (p.symm x) (p.symm y) := by
      simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,mul_ite,apply_ite]
    rw [act]; simp [mu,single_apply,g,f]
  simpa only [he] using h ⟨U,hu⟩ (mu i i) (mu j j)

lemma coeff [Nonempty I] (h : Inv b) :
    ∃ a c : ℂ, ∀ i j : I, b (mu i i) (mu j j) = (if i = j then a else 0) + c := by
  obtain ⟨x⟩ := ‹Nonempty I›
  by_cases hx : ∃ y, x ≠ y
  · obtain ⟨y,hy⟩ := hx
    refine ⟨b (mu x x) (mu x x) - b (mu x x) (mu y y), b (mu x x) (mu y y),fun i j => ?_⟩
    by_cases hij : i = j
    · subst j; simpa using perm h (Equiv.swap x i) x x
    let σ := Equiv.swap x i
    have he : σ x = i := Equiv.swap_apply_left _ _
    have hne : σ y ≠ i := he ▸ σ.injective.ne (Ne.symm hy)
    have e := perm h (σ.trans (Equiv.swap (σ y) j)) x y
    simpa [he,Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hij,hij] using e
  · push Not at hx
    refine ⟨0,b (mu x x) (mu x x),fun i j => ?_⟩
    rw [← hx i,← hx j]; simp

lemma off (hb : HermitianForm b) (h : Inv b) (i j k : I) (hj : j ≠ k) :
    b (mu i i) (mu j k) = 0 := by
  let d : I → ℂ := fun x => if x = j then -1 else 1
  let U := diagonal d
  have hu : Uᴴ = U := by
    ext x y
    by_cases e : x = y
    · subst y; by_cases g : x = j <;> simp [U,d,g]
    simp [U,conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  have un : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,hu]
    unfold U
    rw [diagonal_mul_diagonal,show (fun x => d x * d x) = fun _ => 1 by funext t; unfold d; split <;> simp,diagonal_one]
  have eval (x y : I) : U * mu x y * Uᴴ = (d x * d y) • mu x y := by
    rw [hu]
    ext u v
    simp only [U,mu,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,single_apply]
    split
    · rename_i he; rw [he.1,he.2]; simp
    · simp
  have g := h ⟨U,un⟩ (mu i i) (mu j k)
  change b (U * mu i i * Uᴴ) (U * mu j k * Uᴴ) = _ at g
  rw [eval,eval,show d i * d i = 1 by unfold d; split <;> simp,one_smul,hb.2.2.2.1,
    show d j * d k = -1 by simp [d,Ne.symm hj]] at g
  linear_combination -g / 2

lemma right (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (i : I) (W : Mat I) : b (mu i i) W = a * W i i + c * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := b (mu i i)
    map_zero' := by simpa using hb.2.2.2.1 0 (mu i i) (0:Mat I)
    map_add' := hb.2.2.1 (mu i i) }
  have hs (j k : I) : f (single j k (W j k)) =
      if k = j then (if i = j then a * W j j else 0) + c * W j j else 0 := by
    have ee : single j k (W j k) = (W j k) • mu j k := by simp [mu,smul_single]
    change b (mu i i) _ = _
    rw [ee,hb.2.2.2.1]
    by_cases g : k = j
    · subst k
      rw [he,if_pos rfl]
      split <;> ring
    rw [if_neg g,off hb h _ _ _ (Ne.symm g),mul_zero]
  change f W = _
  conv => lhs; rw [matrix_eq_sum_single W]
  simp only [map_sum,hs,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_add_distrib,
    Finset.sum_ite_eq,← Finset.mul_sum,Matrix.trace,Matrix.diag_apply]

lemma diag (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (d : I → ℂ) (W : Mat I) : b (diagonal d) W =
    a * ((diagonal d)ᴴ * W).trace + c * (diagonal d)ᴴ.trace * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := fun X => b X W
    map_zero' := by simpa using hb.2.1 0 (0:Mat I) W
    map_add' := fun X Y => hb.1 X Y W }
  have hs (i : I) : f (single i i (d i)) = conj (d i) * (a * W i i + c * W.trace) := by
    change b _ _ = _
    rw [show single i i (d i) = (d i) • mu i i by simp [mu,smul_single],
      hb.2.1,right hb h a c he]
  have ed : (diagonal d)ᴴ = diagonal (fun i => conj (d i)) := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  change f (diagonal d) = _
  rw [ed,← sum_single_eq_diagonal d,map_sum,trace_diagonal]
  have eq : (diagonal (fun i => conj (d i)) * W).trace = ∑ i, conj (d i) * W i i := by
    simp [Matrix.trace,diagonal_mul]
  rw [eq,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  simp only [hs]
  exact Finset.sum_congr rfl fun i _ => by ring

end Invariant
open Invariant Matrix

 theorem invariantForm [Nonempty I]
    (b : Matrix I I ℂ → Matrix I I ℂ → ℂ) (hb : HermitianForm b)
    (hinv : ∀ (U : Matrix.unitaryGroup I ℂ) V W,
      b ((U : Matrix I I ℂ) * V * (U : Matrix I I ℂ)ᴴ)
        ((U : Matrix I I ℂ) * W * (U : Matrix I I ℂ)ᴴ) = b V W) :
    ∃ alpha beta : ℂ, ∀ V W,
      b V W = alpha * (Vᴴ * W).trace + beta * (Vᴴ).trace * W.trace := by
  obtain ⟨a,c,he⟩ := Invariant.coeff (b := b) hinv
  refine ⟨a,c,fun V W => ?_⟩
  let F := fun X : Mat I => b X W - (a * (Xᴴ * W).trace + c * Xᴴ.trace * W.trace)
  have herm (X : Mat I) (h : X.IsHermitian) : F X = 0 := by
    let U := h.eigenvectorUnitary
    let D := diagonal (fun i => (h.eigenvalues i : ℂ))
    have hu : U.val * U.valᴴ = 1 := U.property.2
    have hx : X = U.val * D * U.valᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have e := hinv U D (U.valᴴ * W * U.val)
    rw [← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,hu,Matrix.one_mul,
      Matrix.mul_assoc W,hu,Matrix.mul_one] at e
    unfold F
    rw [hx,e,Invariant.diag hb hinv a c he,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc U.val Dᴴ,
      trace_mul_cycle U.val Dᴴ U.valᴴ]
    have hv : U.valᴴ * U.val = 1 := U.property.1
    rw [hv,Matrix.one_mul,Matrix.mul_assoc _ U.valᴴ W,trace_mul_cycle U.val Dᴴ,
      trace_mul_comm _ Dᴴ]
    rw [trace_mul_cycle U.valᴴ W U.val,hu,Matrix.one_mul]
    simp only [Matrix.mul_assoc,sub_self,D]
  have add (X Y : Mat I) : F (X + Y) = F X + F Y := by
    unfold F
    rw [hb.1,conjTranspose_add,Matrix.add_mul,trace_add,trace_add]; ring
  have scale (r : ℂ) (X : Mat I) : F (r • X) = conj r * F X := by
    unfold F
    rw [hb.2.1,conjTranspose_smul,Matrix.smul_mul,trace_smul,trace_smul,← starRingEnd_apply,
      smul_eq_mul,smul_eq_mul]; ring
  have u := herm (V + Vᴴ) (by unfold Matrix.IsHermitian; simp [add_comm])
  have v := herm (Complex.I • V + (-Complex.I) • Vᴴ) (by
    unfold Matrix.IsHermitian
    simp [conjTranspose_smul,← starRingEnd_apply,add_comm])
  rw [add] at u
  rw [add,scale,scale,map_neg,Complex.conj_I,neg_neg] at v
  have hv : F V = F Vᴴ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show Complex.I * (F V - F Vᴴ) = 0 by linear_combination -v)).resolve_left
    exact Complex.I_ne_zero
  apply sub_eq_zero.mp
  change F V = 0
  linear_combination (u + hv) / 2

end Moment

namespace Moments
open Moment Moment.Invariant
abbrev G (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ
local instance prob (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) := ⟨Measure.haarMeasure_self⟩
variable {d : ℕ}
variable (R : G d → Mat I)
def B (X Y : Mat I) (U : G d) : ℂ := (Xᴴ * R U).trace * (Y * R U).trace
def avg (X Y : Mat I) := ∫ U, B R X Y U ∂Schur.unitaryHaar d
variable (rc : Continuous R) (her : ∀ U, (R U)ᴴ = R U)
include rc in
lemma bi (X Y : Mat I) : Integrable (B R X Y) (Schur.unitaryHaar d) := by
  have h : Continuous (B R X Y) := by unfold B; fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
include rc her in
lemma form : HermitianForm (avg R) := by
  refine ⟨fun X Y Z => ?_, fun a X Y => ?_, fun X Y Z => ?_, fun a X Y => ?_, fun X Y => ?_⟩
  · unfold avg
    rw [← integral_add (bi R rc X Z) (bi R rc Y Z)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_add,Matrix.add_mul,trace_add]; ring
  · unfold avg
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← starRingEnd_apply]; ring
  · unfold avg
    rw [← integral_add (bi R rc X Y) (bi R rc X Z)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,Matrix.mul_add,Matrix.add_mul,trace_add]; ring
  · unfold avg
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]; ring
  · unfold avg
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with U
    have ht (M : Mat I) : conj M.trace = Mᴴ.trace := by simp
    simp only [B,map_sub,map_mul,map_inv₀,map_natCast,ht,conjTranspose_mul,her U,
      conjTranspose_conjTranspose]
    rw [trace_mul_comm (R U) Y, trace_mul_comm (R U) Xᴴ,mul_comm]

def Invar := ∀ V : Matrix.unitaryGroup I ℂ, ∃ H : G d, ∀ U, R (H * U) = V.val * R U * V.valᴴ
lemma inv (hi : Invar R) : Inv (avg R) := by
  intro V X Y
  obtain ⟨H,he⟩ := hi V
  have hm : (Schur.unitaryHaar d).IsMulLeftInvariant := by unfold Schur.unitaryHaar; infer_instance
  unfold avg
  rw [← integral_mul_left_eq_self _ H]
  apply integral_congr_ae
  filter_upwards with U
  let f := fun Z : Mat I => V.val * Z * V.valᴴ
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have fm (D E : Mat I) : f D * f E = f (D*E) := by
    unfold f
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V.valᴴ,hv,Matrix.mul_one,
      Matrix.mul_assoc V.val]
  have ft (D : Mat I) : (f D).trace = D.trace := by
    unfold f
    rw [trace_mul_cycle,hv,Matrix.one_mul]
  have hs : (f X)ᴴ = f Xᴴ := by
    unfold f
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hr : R (H * U) = f (R U) := he U
  change B R (f X) (f Y) (H*U) = B R X Y U
  simp only [B,hr,hs,fm,ft]
lemma tr (i j : I) (X : Mat I) : (mu i j * X).trace = X j i := by
  simp [Matrix.trace,diag_apply,mu,Matrix.mul_apply,single_apply,ite_mul,ite_and]
lemma starMu (i j : I) : (mu i j)ᴴ = mu j i := by simp [mu]
lemma trMu (i j : I) : (mu i j).trace = if i=j then 1 else 0 := by
  simp [Matrix.trace,diag_apply,mu,single_apply,ite_and,eq_comm]
end Moments

namespace Moments
local instance probM (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) := ⟨Measure.haarMeasure_self⟩
open Moment Moment.Invariant
variable {d : ℕ}
def cross (i j k l : I) : ℂ := (if i=l ∧ j=k then 1 else 0) + (if i=j ∧ k=l then 1 else 0)
lemma moment [Nonempty I] (R : G d → Mat I) (rc : Continuous R) (her : ∀ U, (R U)ᴴ = R U)
    (hi : Invar R) (ht : ∀ U, (R U).trace = 1)
    (hp : ∀ U i j k l, R U i j * R U k l = R U i l * R U k j) (i j k l : I) :
    (∫ U, R U i j * R U k l ∂Schur.unitaryHaar d) =
      cross i j k l / ((Fintype.card I:ℂ) * ((Fintype.card I:ℂ)+1)) := by
  obtain ⟨a,c,h⟩ := invariantForm _ (form R rc her) (inv R hi)
  have e (x y z w : I) :
      (∫ U, R U x y * R U z w ∂Schur.unitaryHaar d) =
      (if x=w ∧ y=z then a else 0) + (if x=y ∧ z=w then c else 0) := by
    have g := h (mu x y) (mu w z)
    rw [starMu,tr,trMu,trMu] at g
    simp only [avg,B,starMu,tr] at g
    rw [g]
    simp [mu,single_apply,ite_and,eq_comm,mul_ite]; split_ifs <;> rfl
  let p := (a+c)/2
  have he (x y z w : I) :
      (∫ U, R U x y * R U z w ∂Schur.unitaryHaar d) = cross x y z w * p := by
    have eq : (∫ U, R U x y * R U z w ∂Schur.unitaryHaar d) =
        (∫ U, R U x w * R U z y ∂Schur.unitaryHaar d) := by
      apply integral_congr_ae; filter_upwards with U; exact hp U x y z w
    rw [e,e] at eq
    rw [e,cross]
    simp only [eq_comm (a := z) (b := y),eq_comm (a := z) (b := w)] at eq ⊢
    unfold p
    split_ifs at * <;> first | ring1 | linear_combination eq/2 | linear_combination -eq/2
  have int (x y : I) : Integrable (fun U => R U x x * R U y y) (Schur.unitaryHaar d) := by
    have u := bi R rc (mu x x) (mu y y)
    unfold B at u; simpa only [starMu,tr] using u
  have norm : (∑ x : I, ∑ y : I, cross x x y y) * p = 1 := by
    simp only [Finset.sum_mul,← he]
    have inner (x : I) := integral_finsetSum Finset.univ (fun y _ => int x y)
    simp_rw [← inner]
    rw [← integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => int x y))]
    have t (U : G d) : (∑ x, ∑ y, R U x x * R U y y) = 1 := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      change (R U).trace * (R U).trace = 1
      rw [ht,mul_one]
    simp [t,Measure.real]
  have v : (∑ x : I, ∑ y : I, cross x x y y) =
      (Fintype.card I:ℂ)*((Fintype.card I:ℂ)+1) := by
    simp [cross,Finset.sum_add_distrib];ring
  rw [v,mul_comm] at norm
  have hn : (Fintype.card I:ℂ)*((Fintype.card I:ℂ)+1) ≠ 0 := right_ne_zero_of_mul_eq_one norm
  rw [he,eq_div_iff hn,mul_assoc,norm,mul_one]
end Moments

namespace Moments
open Moment.Invariant
abbrev Q (n : ℕ) := QnnSchurIndex n
abbrev UQ (n : ℕ) := G (2^n)
variable (S : SchurFrame n) (ψ : EuclideanSpace ℂ (Qubits n))
def col (φ : EuclideanSpace ℂ I) : Matrix I Unit ℂ := Matrix.of fun i _ => φ i
lemma pure (φ : EuclideanSpace ℂ I) : pureDensity φ = col φ * (col φ)ᴴ := by
  ext i j; simp [pureDensity,col,Matrix.mul_apply,Complex.star_def]
lemma conjPure (A : Mat I) (φ : EuclideanSpace ℂ I) :
    pureDensity (act A φ) = A * pureDensity φ * Aᴴ := by
  have h : col (act A φ) = A * col φ := by ext; rfl
  rw [pure,pure,h,conjTranspose_mul];simp only [Matrix.mul_assoc]
lemma hu (U : UQ n) : (haarQubitUnitary U)ᴴ * haarQubitUnitary U = 1 := by
  let e := bitsEquivFin n
  have h : U.valᴴ * U.val = 1 := U.property.1
  ext i j
  have he := congrArg (fun M : Mat (Fin (2^n)) => M (e i) (e j)) h
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at he
  rw [Matrix.mul_apply,Matrix.one_apply,← he]
  exact e.sum_comp (fun k => star (U k (e i)) * U k (e j))
lemma onMul (U V : UQ n) :
    haarQubitUnitary (U*V) = haarQubitUnitary U * haarQubitUnitary V := by
  ext i j
  let e := bitsEquivFin n
  change (U.val * V.val) (e i) (e j) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (e.sum_comp (fun k => U (e i) k * V k (e j))).symm

lemma liftU (W : Matrix.unitaryGroup (Qubits n) ℂ) :
    ∃ V : UQ n, haarQubitUnitary V = W.val := by
  let e := bitsEquivFin n
  let A := W.val.submatrix e.symm e.symm
  have h : A ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    have hh : W.valᴴ * W.val = 1 := W.property.1
    ext i j
    have t := congrArg (fun B : Mat (Qubits n) => B (e.symm i) (e.symm j)) hh
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at t
    rw [Matrix.mul_apply,Matrix.one_apply,← t]
    exact e.symm.sum_comp (fun k => star (W k (e.symm i)) * W k (e.symm j))
  refine ⟨⟨A,h⟩,?_⟩
  ext i j
  change W.val (e.symm (e i)) (e.symm (e j)) = _
  simp

def R (U : UQ n) : Mat (Q n) := S.matrix * haarPureInput ψ U * S.matrixᴴ
lemma rc : Continuous (R S ψ) := by
  have h : Continuous (fun U : UQ n => haarQubitUnitary U) := by
    apply continuous_matrix
    intro x y
    exact Continuous.matrix_elem continuous_subtype_val _ _
  unfold R haarPureInput
  simp_rw [conjPure]
  fun_prop
lemma ri : Invar (R S ψ) := by
  intro V
  let W := S.matrixᴴ * V.val * S.matrix
  have hw : W ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    have h : V.valᴴ * V.val = 1 := V.property.1
    simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.matrix S.matrixᴴ,S.rows,Matrix.one_mul,
      ← Matrix.mul_assoc V.valᴴ V.val,h,Matrix.one_mul,S.columns]
  obtain ⟨H,hH⟩ := liftU (n := n) ⟨W,hw⟩
  change haarQubitUnitary H = W at hH
  refine ⟨H,fun U => ?_⟩
  have g : S.matrix * W = V.val * S.matrix := by
    unfold W;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S.rows,Matrix.one_mul]
  have h := congrArg Matrix.conjTranspose g
  simp only [conjTranspose_mul] at h
  simp only [R,haarPureInput,conjPure,onMul,hH,conjTranspose_mul,Matrix.mul_assoc]
  rw [h,← Matrix.mul_assoc S.matrix W,g,Matrix.mul_assoc]
lemma rt (hs : IsState ψ) (U : UQ n) : (R S ψ U).trace = 1 := by
  rw [R,trace_mul_cycle,S.columns,Matrix.one_mul,haarPureInput,conjPure,
    trace_mul_cycle,hu,Matrix.one_mul]
  have g := EuclideanSpace.norm_sq_eq ψ
  rw [show ‖ψ‖ = 1 from hs,one_pow] at g
  rw [← Complex.ofReal_one,← show (∑ i, ‖ψ i‖ ^ 2) = 1 from g.symm,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change ψ i * conj (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
lemma rp (U : UQ n) : ∃ v : Matrix (Q n) Unit ℂ, R S ψ U = v * vᴴ := by
  refine ⟨S.matrix * col (act (haarQubitUnitary U) ψ),?_⟩
  simp only [R,haarPureInput,pure,conjTranspose_mul,Matrix.mul_assoc]
include S in
lemma cardQ : Fintype.card (Q n) = 2^n := by
  have h := trace_mul_comm S.matrix S.matrixᴴ
  rw [S.rows,S.columns,trace_one,trace_one] at h
  have he : Fintype.card (Q n) = Fintype.card (Qubits n) := by exact_mod_cast h
  rw [he,Fintype.card_congr (bitsEquivFin n),Fintype.card_fin]
end Moments

namespace Moments
local instance probP (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) := ⟨Measure.haarMeasure_self⟩
open Moment.Invariant
variable (S : SchurFrame n) (ψ : EuclideanSpace ℂ (Qubits n)) (m : Sector n)
lemma entry (hs : IsState ψ) (i j k l : Q n) :
    (∫ U, R S ψ U i j * R S ψ U k l ∂Schur.unitaryHaar (2^n)) =
    cross i j k l / ((2:ℂ)^n * (2^n+1)) := by
  haveI : Nonempty (Q n) := Fintype.card_pos_iff.mp (by rw [cardQ S];positivity)
  have h (U : UQ n) : (R S ψ U)ᴴ = R S ψ U := by
    obtain ⟨v,hv⟩ := rp S ψ U
    rw [hv,conjTranspose_mul,conjTranspose_conjTranspose]
  have g (U : UQ n) (a b c e : Q n) :
      R S ψ U a b * R S ψ U c e = R S ψ U a e * R S ψ U c b := by
    obtain ⟨v,hv⟩ := rp S ψ U
    simp [hv,Matrix.mul_apply]; ring
  rw [moment _ (rc S ψ) h (ri S ψ) (rt S ψ hs) g,cardQ S,Nat.cast_pow,Nat.cast_ofNat]
abbrev Mult := Fin (qnnSectorMultiplicity n m)
abbrev Dim := Fin (blockDim n m)
def atI (v : Mult m) (i : Dim m) : Q n := ⟨m,v,i⟩
def sub (v : Mult m) (U : UQ n) := schurCompression S m v (haarPureInput ψ U)
lemma elt (v : Mult m) (U : UQ n) (i j : Dim m) :
    sub S ψ m v U i j = R S ψ U (atI m v i) (atI m v j) := by
  simp only [sub,schurCompression,Matrix.mul_apply,rowMap,conjTranspose_apply,atI,R]
lemma intE (v w : Mult m) (i j k l : Dim m) :
    Integrable (fun U => sub S ψ m v U i j * sub S ψ m w U k l) (Schur.unitaryHaar (2^n)) := by
  simp only [elt]
  have h (a b : Q n) := Continuous.matrix_elem (rc S ψ) a b
  exact ((h _ _).mul (h _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma intAB (v w : Mult m) :
    Integrable (fun U => (sub S ψ m v U * sub S ψ m w U).trace) (Schur.unitaryHaar (2^n)) := by
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => intE S ψ m v w i j j i
lemma intTT (v w : Mult m) :
    Integrable (fun U => (sub S ψ m v U).trace * (sub S ψ m w U).trace) (Schur.unitaryHaar (2^n)) := by
  simp only [trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => intE S ψ m v w j j i i
lemma pair (hs : IsState ψ) (v w : Mult m) :
    (∫ U, deltaPair (sub S ψ m v U) (sub S ψ m w U) ∂Schur.unitaryHaar (2^n)) =
      if v=w then ((blockDim n m:ℝ)^2-1)/((2:ℝ)^n*(2^n+1)) else 0 := by
  unfold deltaPair
  refine (integral_re ((intAB S ψ m v w).sub ((intTT S ψ m v w).div_const (blockDim n m:ℂ)))).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (intAB S ψ m v w) ((intTT S ψ m v w).div_const (blockDim n m:ℂ)), integral_div]
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => intE S ψ m v w i j j i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => intE S ψ m v w j j i i)]
  simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ => intE S ψ m v w i j j i),
    fun i => integral_finsetSum Finset.univ (fun j _ => intE S ψ m v w j j i i)]
  have hp : (blockDim n m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold blockDim;omega)
  simp only [elt,entry S ψ hs,← Finset.sum_div,cross,atI]
  have hd : (0:ℝ) < blockDim n m := by exact_mod_cast (show 0 < blockDim n m by unfold blockDim;omega)
  have e (x : ℝ) : ((x:ℂ)/((2:ℂ)^n*(2^n+1))).re = x / ((2:ℝ)^n*(2^n+1)) := by
    exact (congrArg Complex.re (show (x:ℂ)/((2:ℂ)^n*(2^n+1)) =
      ((x / ((2:ℝ)^n*(2^n+1)):ℝ):ℂ) by push_cast <;> rfl)).trans (Complex.ofReal_re _)
  by_cases h : v=w
  · subst w
    simp [Finset.sum_add_distrib,eq_comm]
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_add,e]
    field_simp;ring
  · simp [h,Finset.sum_add_distrib,eq_comm]
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,e]
    field_simp;ring
end Moments

namespace Moments
variable (S : SchurFrame n) (ψ : EuclideanSpace ℂ (Qubits n)) (m : Sector n)
lemma total (hs : IsState ψ) :
    (∫ V, centeredDelta (aggregate S m (haarPureInput ψ V)) ∂(Schur.unitaryHaar (2 ^ n))) =
        (qnnSectorMultiplicity n m : ℝ) * ((blockDim n m : ℝ) ^ 2 - 1) /
          ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
  have i (v w : Mult m) :
      Integrable (fun U => deltaPair (sub S ψ m v U) (sub S ψ m w U)) (Schur.unitaryHaar (2^n)) :=
    ((intAB S ψ m v w).sub ((intTT S ψ m v w).div_const (blockDim n m:ℂ))).re
  have e (U : UQ n) : centeredDelta (aggregate S m (haarPureInput ψ U)) =
      ∑ v, ∑ w, deltaPair (sub S ψ m v U) (sub S ψ m w U) := by
    simp only [centeredDelta,deltaPair,aggregate,sub,Matrix.sum_mul,Matrix.mul_sum,
      trace_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [e]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun w _ => i v w)]
  simp_rw [fun v => integral_finsetSum Finset.univ (fun w _ => i v w),pair S ψ m hs]
  simp [Mult,mul_div_assoc]
lemma bound (hn : 1 ≤ n) :
    (qnnSectorMultiplicity n m:ℝ) * ((blockDim n m:ℝ)^2-1) /
      ((2:ℝ)^n*(2^n+1)) ≤ 4*(n:ℝ)^2 / (2:ℝ)^n := by
  have h : qnnSectorMultiplicity n m ≤ 2^n := (Nat.sub_le _ _).trans (Nat.choose_le_two_pow _ _)
  have h1 : (qnnSectorMultiplicity n m:ℝ) ≤ (2:ℝ)^n+1 :=
    le_trans (by exact_mod_cast h : (qnnSectorMultiplicity n m:ℝ) ≤ (2:ℝ)^n) (by linarith)
  have h2 : (blockDim n m:ℝ) ≤ 2*n := by
    exact_mod_cast (show blockDim n m ≤ 2*n by unfold blockDim;omega)
  have h3 : (blockDim n m:ℝ)^2-1 ≤ 4*(n:ℝ)^2 := by nlinarith
  rw [mul_comm ((2:ℝ)^n) ((2:ℝ)^n+1),← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm (4*(n:ℝ)^2)]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))
end Moments

theorem solution :
    (∀ (n : ℕ) (S : SchurFrame n) (m : Sector n)
      (psi : EuclideanSpace ℂ (Qubits n)), IsState psi →
      (∀ nu nuOther : Fin (qnnSectorMultiplicity n m),
        (∫ V, deltaPair (schurCompression S m nu (haarPureInput psi V))
          (schurCompression S m nuOther (haarPureInput psi V)) ∂(QAlgorithms.Schur.unitaryHaar (2 ^ n))) =
          if nu = nuOther then ((blockDim n m : ℝ) ^ 2 - 1) /
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) else 0) ∧
      (∫ V, centeredDelta (aggregate S m (haarPureInput psi V)) ∂(QAlgorithms.Schur.unitaryHaar (2 ^ n))) =
        (qnnSectorMultiplicity n m : ℝ) * ((blockDim n m : ℝ) ^ 2 - 1) /
          ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (S : SchurFrame n) (m : Sector n)
      (psi : EuclideanSpace ℂ (Qubits n)), IsState psi →
      (∫ V, centeredDelta (aggregate S m (haarPureInput psi V)) ∂(QAlgorithms.Schur.unitaryHaar (2 ^ n))) ≤
        C * (n : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  constructor
  · intro n S m ψ hs
    exact ⟨Moments.pair S ψ m hs, Moments.total S ψ m hs⟩
  · refine ⟨4, by norm_num,1,?_⟩
    intro n hn S m ψ hs
    rw [Moments.total S ψ m hs]
    exact Moments.bound m hn

end
