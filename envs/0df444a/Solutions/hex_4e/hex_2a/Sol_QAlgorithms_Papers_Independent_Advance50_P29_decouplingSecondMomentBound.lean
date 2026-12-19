-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.decouplingSecondMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:51:18.259893+00:00
-- url     : https://prove2.me/submissions/5c0ff8b6-2c1a-406d-97a4-1a22d534688d

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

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

namespace DecMom
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
abbrev G (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
abbrev UG (X : Type) [Fintype X] := G (Fintype.card X)
local instance prob (m : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar m) := ⟨Measure.haarMeasure_self⟩

lemma onMul (U V : UG I) :
    unitaryOn (I := I) (U*V) = unitaryOn U * unitaryOn V := by
  ext i j
  let e := Fintype.equivFin I
  change (U.val * V.val) (e i) (e j) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (e.sum_comp (fun k => U (e i) k * V k (e j))).symm

lemma liftU (W : Matrix.unitaryGroup I ℂ) :
    ∃ V : UG I, unitaryOn (I := I) V = W.val := by
  let e := Fintype.equivFin I
  let A := W.val.submatrix e.symm e.symm
  have h : A ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    have hh : W.valᴴ * W.val = 1 := W.property.1
    ext i j
    have t := congrArg (fun B : Matrix I I ℂ => B (e.symm i) (e.symm j)) hh
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at t
    rw [Matrix.mul_apply,Matrix.one_apply,← t]
    exact e.symm.sum_comp (fun k => star (W k (e.symm i)) * W k (e.symm j))
  refine ⟨⟨A,h⟩,?_⟩
  ext i j
  change W.val (e.symm (e i)) (e.symm (e j)) = _
  simp

def B (C : CodeProjection I) (X Y : Mat I) (U : UG I) : ℂ :=
  let R := rotatedDensity C U
  (Xᴴ * R * Y * R).trace - (C.dimension:ℂ)⁻¹ * (Xᴴ * R).trace * (Y * R).trace
def avg (C : CodeProjection I) (X Y : Mat I) := ∫ U, B C X Y U ∂Schur.unitaryHaar (Fintype.card I)
variable (C : CodeProjection I)
lemma rc : Continuous (rotatedDensity C) := by
  have h : Continuous (fun U : UG I => unitaryOn (I := I) U) := by
    apply continuous_matrix
    intro x y
    exact Continuous.matrix_elem continuous_subtype_val _ _
  exact (h.mul continuous_const).mul h.star
lemma bi (X Y : Mat I) : Integrable (B C X Y) (Schur.unitaryHaar (Fintype.card I)) := by
  have h := rc C
  have hc : Continuous (B C X Y) := by
    unfold B
    dsimp only
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma props (U : UG I) :
    let R := rotatedDensity C U
    Rᴴ = R ∧ R.trace = 1 ∧ R * R = (C.dimension:ℂ)⁻¹ • R := by
  let V : Mat I := unitaryOn U
  have hu : Vᴴ * V = 1 := by
    have he := onMul (I := I) U⁻¹ U
    rw [inv_mul_cancel] at he
    change Vᴴ * V = _
    refine Eq.trans he.symm ?_
    ext i j
    change (1 : Matrix (Fin (Fintype.card I)) _ ℂ) _ _ = _
    simp [unitaryOn,Matrix.one_apply]
  have hz : (C.dimension:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  have hp : (codeDensity C)ᴴ = codeDensity C := by
    simp [codeDensity,conjTranspose_smul,C.hermitian.eq]
  dsimp only [rotatedDensity]
  change (V * _ * Vᴴ)ᴴ = _ ∧ (V * _ * Vᴴ).trace = _ ∧ V * _ * Vᴴ * (V * _ * Vᴴ) = _
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hp,← Matrix.mul_assoc]
  · rw [trace_mul_cycle,hu,Matrix.one_mul,codeDensity,trace_smul,C.trace_eq,smul_eq_mul,
      inv_mul_cancel₀ hz]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc V]
    have e : codeDensity C * codeDensity C = (C.dimension:ℂ)⁻¹ • codeDensity C := by
      rw [codeDensity,Matrix.smul_mul,Matrix.mul_smul,C.idempotent]
    rw [e,Matrix.mul_smul,Matrix.smul_mul]

lemma form : HermitianForm (avg C) := by
  refine ⟨fun X Y Z => ?_, fun a X Y => ?_, fun X Y Z => ?_, fun a X Y => ?_, fun X Y => ?_⟩
  · unfold avg
    rw [← integral_add (bi C X Z) (bi C Y Z)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_add,Matrix.add_mul,trace_add]; ring
  · unfold avg
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← starRingEnd_apply]; ring
  · unfold avg
    rw [← integral_add (bi C X Y) (bi C X Z)]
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
    simp only [B,map_sub,map_mul,map_inv₀,map_natCast,ht,conjTranspose_mul,(props C U).1,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (rotatedDensity C U) (Xᴴ * _),trace_mul_comm (rotatedDensity C U) Y,
      trace_mul_comm (rotatedDensity C U) Xᴴ]
    simp only [Matrix.mul_assoc]; ring

lemma inv : Inv (avg C) := by
  intro V X Y
  obtain ⟨H,he⟩ := liftU V
  have hm : (Schur.unitaryHaar (Fintype.card I)).IsMulLeftInvariant := by unfold Schur.unitaryHaar; infer_instance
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
  have hr : rotatedDensity C (H * U) = f (rotatedDensity C U) := by
    simp only [rotatedDensity,onMul,he,f,conjTranspose_mul,Matrix.mul_assoc]
  change B C (f X) (f Y) (H*U) = B C X Y U
  simp only [B,hr,hs,fm,ft]

lemma sumB (U : UG I) :
    ∑ i, ∑ j, B C (mu i j) (mu i j) U = 1 - ((C.dimension:ℂ) ^ 2)⁻¹ := by
  let R := rotatedDensity C U
  obtain ⟨hr,ht,h2⟩ := props C U
  change Rᴴ = R at hr
  change R.trace = 1 at ht
  change R * R = _ at h2
  have tr (i j : I) (X : Mat I) : (mu i j * X).trace = X j i := by
    simp [Matrix.trace,diag_apply,mu,Matrix.mul_apply,single_apply,ite_mul,ite_and]
  have e (i j : I) : B C (mu i j) (mu i j) U =
      R i i * R j j - (C.dimension:ℂ)⁻¹ * R i j * R j i := by
    have t : (mu i j)ᴴ = mu j i := by simp [mu]
    simp only [B,t,Matrix.mul_assoc,tr]
    change (R * (mu i j * R)) i j - _ = _
    congr 1
    have u (t : I) : (mu i j * R) t j = if i = t then R j j else 0 := by simp [mu,Matrix.mul_apply,single_apply,ite_and,ite_mul]
    rw [Matrix.mul_apply]
    simp [u,mul_ite]
  have hs : ∑ i, R i i = 1 := ht
  have hq : ∑ i, ∑ j, R i j * R j i = (C.dimension:ℂ)⁻¹ := by
    change (R * R).trace = _
    rw [h2,trace_smul,ht,smul_eq_mul,mul_one]
  simp only [e,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,hs,mul_one,hq,sq,_root_.mul_inv_rev]

lemma summed : ∑ i, ∑ j, avg C (mu i j) (mu i j) = 1 - ((C.dimension:ℂ) ^ 2)⁻¹ := by
  unfold avg
  simp_rw [← integral_finsetSum _ (fun _ _ => bi C _ _)]
  rw [← integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => bi C _ _)]
  simp [sumB]

lemma coeffs [Nonempty I] :
    ∃ a c : ℂ, (∀ X Y, avg C X Y = a * (Xᴴ * Y).trace + c * Xᴴ.trace * Y.trace) ∧
    a + c * (Fintype.card I:ℂ) = 0 ∧
    a * (Fintype.card I:ℂ)^2 + c * (Fintype.card I:ℂ) =
      1 - ((C.dimension:ℂ)^2)⁻¹ := by
  obtain ⟨a,c,h⟩ := invariantForm _ (form C) (inv C)
  refine ⟨a,c,h,?_,?_⟩
  · have hz : avg C 1 1 = 0 := by
      unfold avg
      have hh (U : UG I) : B C 1 1 U = 0 := by
        obtain ⟨_,ht,h2⟩ := props C U
        simp [B,h2,ht,trace_smul]
      simp [hh]
    rw [h,conjTranspose_one,Matrix.one_mul,trace_one,← add_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (by positivity)
  · have hm (i j : I) : avg C (mu i j) (mu i j) = a + if i = j then c else 0 := by
      rw [h,mu,conjTranspose_single,star_one,single_mul_single_same,one_mul]
      have tr (i j : I) : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
        simp [Matrix.trace,diag_apply,single_apply,ite_and,eq_comm]
      by_cases g : i = j
      · subst j; simp [tr]
      simp [tr,g,Ne.symm g]
    have he := summed C
    simp only [hm,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true] at he
    linear_combination he

lemma frob (X : Mat I) : (frobeniusSq X:ℂ) = (Xᴴ * X).trace := by
  simp only [frobeniusSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply]
  rw [Finset.sum_comm]

def block (R X : Mat I) :=
  (C.dimension:ℂ) • (R * X * R - (R * X * R).trace • R)

lemma norm (X : Mat I) (U : UG I) :
    (frobeniusSq (block C (rotatedDensity C U) X):ℂ) = B C X X U := by
  let R := rotatedDensity C U
  let d := (C.dimension:ℂ)
  obtain ⟨hr,ht,h2⟩ := props C U
  change Rᴴ = R at hr
  change R.trace = 1 at ht
  change R * R = d⁻¹ • R at h2
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  let Y := R * X * R
  have yt : Y.trace = d⁻¹ * (X * R).trace := by
    unfold Y
    rw [trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm]
  have hy : Yᴴ = R * Xᴴ * R := by unfold Y; rw [conjTranspose_mul,conjTranspose_mul,hr,Matrix.mul_assoc]
  have ty : Yᴴ.trace = d⁻¹ * (Xᴴ * R).trace := by
    rw [hy,trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm]
  have e : (Yᴴ * Y).trace = d⁻¹ * (d⁻¹ * (Xᴴ * R * X * R).trace) := by
    have hy' : Yᴴ * Y = d⁻¹ • (R * (Xᴴ * R * X) * R) := by
      rw [hy]
      unfold Y
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ R R,h2,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [hy',trace_smul,smul_eq_mul,trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,
      smul_eq_mul,trace_mul_comm]
  have l : Yᴴ * R = d⁻¹ • Yᴴ := by rw [hy,Matrix.mul_assoc _ R R,h2,Matrix.mul_smul]
  have r : R * Y = d⁻¹ • Y := by unfold Y; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h2,Matrix.smul_mul,Matrix.smul_mul]
  rw [frob]
  change ((d • (Y - Y.trace • R))ᴴ * (d • (Y - Y.trace • R))).trace =
    (Xᴴ * R * X * R).trace - d⁻¹ * (Xᴴ * R).trace * (X * R).trace
  have sd : star d = d := by simp [d]
  have sy : star Y.trace = Yᴴ.trace := by simp
  rw [conjTranspose_smul,sd,conjTranspose_sub,conjTranspose_smul,sy,hr,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,l,r,h2]
  simp only [trace_smul,trace_sub,e,ht,ty,yt,smul_eq_mul]
  field_simp
  <;> ring

def scale (I : Type) [Fintype I] (d : ℕ) : ℝ :=
  if Fintype.card I = 1 then 0 else
    (1 - ((d:ℝ)^2)⁻¹) / ((Fintype.card I:ℝ)^2 - 1)

lemma value [Nonempty I] (X : Mat I) : avg C X X =
    ((scale I C.dimension * (frobeniusSq X -
      Complex.normSq X.trace / (Fintype.card I:ℝ)) : ℝ):ℂ) := by
  obtain ⟨a,c,h,hz,ht⟩ := coeffs C
  rw [h,scale]
  split
  · rename_i hm
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hm
    letI : Unique I := ⟨⟨i⟩,hi⟩
    rw [hm,Nat.cast_one,mul_one] at hz
    have hh : a = -c := eq_neg_of_add_eq_zero_left hz
    simp [hh,Matrix.trace,Matrix.mul_apply,conjTranspose_apply]
    <;> ring
  · rename_i hm
    have hp : (1:ℝ) < (Fintype.card I:ℝ) := by
      have : 0 < Fintype.card I := Fintype.card_pos
      exact_mod_cast (show 1 < Fintype.card I by omega)
    have h0 : (Fintype.card I:ℂ)^2 - 1 ≠ 0 := by
      exact_mod_cast (show (Fintype.card I:ℝ)^2 - 1 ≠ 0 by nlinarith)
    have ha : a = (1 - ((C.dimension:ℂ)^2)⁻¹) / ((Fintype.card I:ℂ)^2 - 1) := by
      apply (eq_div_iff h0).mpr
      linear_combination ht - hz
    have hc : c = -a / (Fintype.card I:ℂ) := by
      apply (eq_div_iff (by positivity : (Fintype.card I:ℂ) ≠ 0)).mpr
      linear_combination hz
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,← ha,← frob,
      Complex.normSq_eq_conj_mul_self,hc,trace_conjTranspose,← starRingEnd_apply]
    ring

lemma splitBlock (A : L → Matrix J I ℂ) (U : UG I) :
    frobeniusSq (decoupling A C.dimension (rotatedDensity C U)) =
    ∑ i, ∑ j, (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re := by
  simp only [← norm,Complex.ofReal_re,frobeniusSq,decoupling,block,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,Matrix.mul_assoc,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ f : I → L → ℝ, (∑ x, ∑ j, f x j) = ∑ j, ∑ x, f x j from fun _ => Finset.sum_comm]

end DecMom
open DecMom
theorem exactMoment [Nonempty I] [Nonempty J] (A : L → Matrix J I ℂ)
    (hA : KrausTraceBound A) (hm : MinimalKraus A) (C : CodeProjection I) :
    Integrable (fun U => frobeniusSq (decoupling A C.dimension (rotatedDensity C U)))
      (Schur.unitaryHaar (Fintype.card I)) ∧
    codeAverage C (fun rho => frobeniusSq (decoupling A C.dimension rho)) =
      if Fintype.card I = 1 then 0 else
      ((1 - ((C.dimension : ℝ) ^ 2)⁻¹) / ((Fintype.card I : ℝ) ^ 2 - 1)) *
        ∑ i, ∑ j, (frobeniusSq ((A i)ᴴ * A j) -
          Complex.normSq (((A i)ᴴ * A j).trace) / (Fintype.card I : ℝ)) := by
  unfold codeAverage
  simp_rw [splitBlock]
  have hi (i j : L) : Integrable (fun U => (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re) (Schur.unitaryHaar (Fintype.card I)) := (bi C ((A i)ᴴ * A j) ((A i)ᴴ * A j)).re
  have hr (i : L) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hr i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  have he (i : L) :
      (∫ U, ∑ j, (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re
        ∂Schur.unitaryHaar (Fintype.card I)) =
      scale I C.dimension * ∑ j, (frobeniusSq ((A i)ᴴ * A j) -
          Complex.normSq (((A i)ᴴ * A j).trace) / (Fintype.card I:ℝ)) := by
    rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    refine Eq.trans (integral_re (bi C ((A i)ᴴ * A j) ((A i)ᴴ * A j))) ?_
    exact congrArg Complex.re (value C _)
  simp_rw [he]
  rw [← Finset.mul_sum,scale]
  split <;> simp


namespace DecMom
lemma traceIdentity (A : L → Matrix J I ℂ) :
    ∑ i, ∑ j, frobeniusSq ((A i)ᴴ * A j) =
    frobeniusSq (∑ i, A i * (A i)ᴴ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,frob,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma mixedNorm (A : L → Matrix J I ℂ) :
    frobeniusSq (krausApply A (mixed I)) =
      ((Fintype.card I:ℝ)^2)⁻¹ * (∑ i, ∑ j, frobeniusSq ((A i)ᴴ * A j)) := by
  rw [traceIdentity]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
    frob,krausApply,mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← Finset.smul_sum,
    conjTranspose_smul,star_inv₀,star_natCast,trace_smul,smul_eq_mul,_root_.mul_inv_rev,sq,mul_assoc]

lemma nn (X : Mat I) : 0 ≤ frobeniusSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end DecMom

theorem solution [Nonempty I] [Nonempty J]
    (A : L → Matrix J I ℂ) (hA : KrausTraceBound A) (hm : MinimalKraus A)
    (C : CodeProjection I) :
    Integrable (fun U => frobeniusSq (decoupling A C.dimension (rotatedDensity C U)))
      (Schur.unitaryHaar (Fintype.card I)) ∧
    codeAverage C (fun rho => frobeniusSq (decoupling A C.dimension rho)) ≤
      frobeniusSq (krausApply A (mixed I)) := by
  obtain ⟨hi,he⟩ := exactMoment A hA hm C
  refine ⟨hi,?_⟩
  rw [he]
  split
  · exact nn _
  rename_i hm'
  let m := (Fintype.card I:ℝ)
  let d := (C.dimension:ℝ)
  have h1 : 1 < m := by
    have : 0 < Fintype.card I := Fintype.card_pos
    unfold m
    exact_mod_cast (show 1 < Fintype.card I by omega)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ C.dimension from C.positive)
  have hle : d ≤ m := by unfold d m; exact_mod_cast C.le_ambient
  have h2 : 0 < m^2 - 1 := by nlinarith
  have hd' : 1 ≤ d^2 := by nlinarith
  have hd2 : 0 < d^2 := by linarith
  have hm2 : 0 < m^2 := by linarith
  have hp : 0 ≤ (1 - (d^2)⁻¹) / (m^2 - 1) :=
    div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd')) h2.le
  have hu : (1 - (d^2)⁻¹) / (m^2 - 1) ≤ (m^2)⁻¹ := by
    rw [← one_div (m^2),div_le_div_iff₀ h2 hm2,sub_mul,one_mul,one_mul,
      inv_mul_eq_div]
    have : 1 ≤ m^2 / d^2 := (one_le_div hd2).mpr (by nlinarith)
    linarith
  rw [mixedNorm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => nn _))
  apply mul_le_mul_of_nonneg_left _ hp
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    sub_le_self _ (div_nonneg (Complex.normSq_nonneg _) (by positivity))

end
