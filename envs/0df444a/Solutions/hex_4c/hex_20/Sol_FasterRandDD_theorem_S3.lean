-- Prove2me | solution 1 for FasterRandDD.theorem_S3
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T15:07:21.660047+00:00
-- url     : https://prove2.me/submissions/840f5ddf-6694-41d4-b336-5812ce4ac3c2

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open FasterRandDD

open NormedSpace Set
namespace XY
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

noncomputable def E (a : A) (t : ℝ) := NormedSpace.exp (t • a)
lemma dL (a : A) (t : ℝ) : HasDerivAt (E a) (a * E a t) t :=
  hasDerivAt_exp_smul_const' a t
lemma dR (a : A) (t : ℝ) : HasDerivAt (E a) (E a t * a) t :=
  hasDerivAt_exp_smul_const a t
@[simp] lemma ez (a : A) : E a 0 = 1 := by simp [E]
lemma small {a : A} (h : star a = -a) (t : ℝ) : ‖E a t‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have m : t • a ∈ skewAdjoint A := by change star _ = -_; simp [h]
  have e : star (E a t) * E a t = 1 := (exp_mem_unitary_of_mem_skewAdjoint m).1
  have b : ‖star (E a t) * E a t‖ ≤ 1 := by rw [e]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith
lemma left {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (one_mul _).le)
lemma right {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖y*x‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (mul_one _).le)

lemma grow {f d : ℝ → A} {B b : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (df : ∀ t, HasDerivAt f (d t) t) (db : ∀ t, HasDerivAt B (b t) t)
    (z : ‖f 0‖ ≤ B 0) (h : ∀ t ∈ Ico 0 T, ‖d t‖ ≤ b t) : ‖f T‖ ≤ B T :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (df t).continuousAt.continuousWithinAt)
    (fun t _ => (df t).hasDerivWithinAt) z db h (right_mem_Icc.mpr ht)

noncomputable def C (a b : A) := a*b-b*a
lemma cb (a b : A) : ‖C a b‖ ≤ 2*‖a‖*‖b‖ := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans (le_of_eq (by ring))

-- A first-order commutator estimate, with the linear term on either side.
lemma remL (a b : A) (ha : star a = -a) (T : ℝ) (ht : 0 ≤ T) :
    ‖E a T*b - b*E a T - T • (E a T * C a b)‖ ≤ ‖a‖*‖C a b‖*T^2 := by
  let W := fun t => E a (T-t)
  have dw (x : ℝ) : HasDerivAt W (-(W x * a)) x := by
    simpa [W,Function.comp_def] using (dR a (T-x)).scomp x ((hasDerivAt_id' x).const_sub T)
  have w0 : W 0 = E a T := by simp [W]
  have wt : W T = 1 := by simp [W]
  have aux (p : A) (hp : ∀ t ∈ Ico 0 T, ‖W t * C a b * E a t - p‖ ≤
      2 * ‖a‖ * ‖C a b‖ * t) :
      ‖E a T*b - b*E a T - T • p‖ ≤ ‖a‖*‖C a b‖*T^2 := by
    let f := fun t => E a T*b - W t*b*E a t - t • p
    have df (t : ℝ) : HasDerivAt f (W t * C a b * E a t - p) t := by
      have d := ((((dw t).mul_const b).mul (dL a t)).const_sub (E a T*b)).sub
        ((hasDerivAt_id' t).smul_const p)
      convert d using 1 <;> try rfl
      simp only [C,one_smul]
      noncomm_ring
    have db (t : ℝ) : HasDerivAt (fun x => ‖a‖*‖C a b‖*x^2)
        (2 * ‖a‖ * ‖C a b‖ * t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul (‖a‖*‖C a b‖)) using 1 <;> first | rfl | ring
    simpa [f,wt] using grow ht df db (by simp [f,w0]) hp
  have move (q : A) (t : ℝ) (m : 0 ≤ t) :
      ‖W t*q*E a t - E a T*q‖ ≤ 2*‖a‖*‖q‖*t := by
    let g := fun x => W x*q*E a x - E a T*q
    have dg (x : ℝ) : HasDerivAt g (W x * C q a * E a x) x := by
      convert ((((dw x).mul_const q).mul (dL a x)).sub_const (E a T*q)) using 1 <;> try rfl
      simp only [C]
      noncomm_ring
    apply grow (f := g) m dg (b := fun _ => 2*‖a‖*‖q‖)
      (B := fun x => 2*‖a‖*‖q‖*x) _ (by simp [g,w0])
    · intro x _
      exact (right (small ha x) _).trans ((left (small ha (T-x)) _).trans
        ((cb q a).trans (le_of_eq (by ring))))
    · intro x; simpa using (hasDerivAt_id' x).const_mul (2*‖a‖*‖q‖)
  exact aux _ (fun t m => move _ t m.1)
lemma remR (a b : A) (ha : star a = -a) (T : ℝ) (ht : 0 ≤ T) :
    ‖E a T*b - b*E a T - T • (C a b * E a T)‖ ≤ ‖a‖*‖C a b‖*T^2 := by
  let W := fun t => E a (T-t)
  have dw (x : ℝ) : HasDerivAt W (-(a * W x)) x := by
    simpa [W,Function.comp_def] using (dL a (T-x)).scomp x ((hasDerivAt_id' x).const_sub T)
  have w0 : W 0 = E a T := by simp [W]
  have wt : W T = 1 := by simp [W]
  have aux (p : A) (hp : ∀ t ∈ Ico 0 T, ‖E a t * C a b * W t - p‖ ≤
      2 * ‖a‖ * ‖C a b‖ * t) :
      ‖E a T*b - b*E a T - T • p‖ ≤ ‖a‖*‖C a b‖*T^2 := by
    let f := fun t => E a t*b*W t - b*E a T - t • p
    have df (t : ℝ) : HasDerivAt f (E a t * C a b * W t - p) t := by
      have d := ((((dR a t).mul_const b).mul (dw t)).sub_const (b*E a T)).sub
        ((hasDerivAt_id' t).smul_const p)
      convert d using 1 <;> try rfl
      simp only [C,one_smul]
      noncomm_ring
    have db (t : ℝ) : HasDerivAt (fun x => ‖a‖*‖C a b‖*x^2)
        (2 * ‖a‖ * ‖C a b‖ * t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul (‖a‖*‖C a b‖)) using 1 <;> first | rfl | ring
    simpa [f,wt] using grow ht df db (by simp [f,w0]) hp
  have move (q : A) (t : ℝ) (m : 0 ≤ t) :
      ‖E a t*q*W t - q*E a T‖ ≤ 2*‖a‖*‖q‖*t := by
    let g := fun x => E a x*q*W x - q*E a T
    have dg (x : ℝ) : HasDerivAt g (E a x * C a q * W x) x := by
      convert ((((dR a x).mul_const q).mul (dw x)).sub_const (q*E a T)) using 1 <;> try rfl
      simp only [C]
      noncomm_ring
    apply grow (f := g) m dg (b := fun _ => 2*‖a‖*‖q‖)
      (B := fun x => 2*‖a‖*‖q‖*x) _ (by simp [g,w0])
    · intro x _
      exact (right (small ha (T-x)) _).trans ((left (small ha x) _).trans
        ((cb a q).trans (le_of_eq (by ring))))
    · intro x; simpa using (hasDerivAt_id' x).const_mul (2*‖a‖*‖q‖)
  exact aux _ (fun t m => move _ t m.1)

lemma strang (a b : A) (ha : star a = -a) (hb : star b = -b) (T : ℝ) (ht : 0 ≤ T) :
    ‖E a T * E b T * E a T - E (a+b+a) T‖ ≤ (‖a‖+‖b‖)*‖C a b‖*T^3/3 := by
  let p := a+b+a
  have hp : star p = -p := by simp [p,ha,hb]; abel
  let W := fun t => E p (T-t)
  have dw (x : ℝ) : HasDerivAt W (-(W x * p)) x := by
    simpa [W,Function.comp_def] using (dR p (T-x)).scomp x ((hasDerivAt_id' x).const_sub T)
  let f := fun t => W t * (E a t * E b t * E a t) - E p T
  let r := fun t => E a t*b - b*E a t - t • (E a t * C a b)
  let s := fun t => E b t*a - a*E b t - t • (C b a * E b t)
  have df (t : ℝ) : HasDerivAt f (W t * ((r t * E b t + E a t * s t) * E a t)) t := by
    convert ((dw t).mul (((dL a t).mul (dL b t)).mul (dL a t))).sub_const (E p T) using 1 <;> try rfl
    simp only [p,r,s,C,Pi.mul_apply,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
      smul_sub,mul_assoc]
    have eq := (dL a t).unique (dR a t)
    simp only [show ∀ y : A, E a t * (a * y) = a * (E a t * y) from fun y => by rw [← mul_assoc,← eq,mul_assoc]]
    noncomm_ring
  let c := (‖a‖+‖b‖)*‖C a b‖
  have db (t : ℝ) : HasDerivAt (fun x => c*x^3/3) (c*t^2) t := by
    convert ((((hasDerivAt_id' t).pow 3).const_mul c).div_const 3) using 1 <;> first | rfl | ring
  have g := grow ht df db (by simp [f,W]) (by
    intro t m
    apply (left (small hp (T-t)) _).trans
    apply (right (small ha t) _).trans
    apply (norm_add_le _ _).trans
    apply (add_le_add ((right (small hb t) _).trans (remL a b ha t m.1))
      ((left (small ha t) _).trans (remR b a hb t m.1))).trans
    rw [show ‖C b a‖ = ‖C a b‖ from norm_sub_rev _ _]
    unfold c
    exact le_of_eq (by ring))
  simpa [f,W,c,p] using g

-- The middle block has m pulse intervals. Surround it by the same frame on both sides.
def Valid (p : A) (J m : ℝ) (a : A) : Prop :=
  star a = -a ∧ ‖a - m • p‖ ≤ m*J

lemma layer {p a b u : A} {J m t r : ℝ} (hj : 0 ≤ J) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (va : Valid p J 1 a) (vb : Valid p J m b)
    (err : ‖u - E b t‖ ≤ r) :
    Valid p J (m+2) (a+b+a) ∧
    ‖E a t*u*E a t - E (a+b+a) t‖ ≤
      r + ((m+1)*(‖p‖+J))*(2*m*((2*‖p‖+J)*J))*t^3/3 := by
  obtain ⟨ha,na⟩ := va
  obtain ⟨hb,nb⟩ := vb
  rw [one_smul,one_mul] at na
  constructor
  · refine ⟨by simp [ha,hb]; abel,?_⟩
    rw [show a+b+a - (m+2) • p = (a-p)+(b-m • p)+(a-p) by rw [add_smul,two_smul]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add na nb)) na).trans
    exact le_of_eq (by ring)
  have aa : ‖a‖ ≤ ‖p‖+J := by
    have e := norm_add_le (a-p) p
    rw [sub_add_cancel] at e
    linarith
  have bb : ‖b‖ ≤ m*(‖p‖+J) := by
    have e := norm_add_le (b-m • p) (m • p)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm] at e
    linarith
  have cc : ‖C a b‖ ≤ 2*m*((2*‖p‖+J)*J) := by
    rw [show C a b = C (a-p) b + C p (b-m • p) by
      simp only [C,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add (cb _ _) (cb _ _)).trans
    apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left na (by norm_num)) bb
      (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left nb (by positivity))).trans
    exact le_of_eq (by ring)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (E a t*E b t*E a t) _).trans
  apply add_le_add
  · rw [← sub_mul,← mul_sub]
    exact (right (small ha t) _).trans ((left (small ha t) _).trans err)
  · apply (strang a b ha hb t ht).trans
    have h : ‖a‖+‖b‖ ≤ (m+1)*(‖p‖+J) := by linarith
    gcongr

lemma chain {p a b c d : A} {J t : ℝ} (hj : 0 ≤ J) (ht : 0 ≤ t)
    (va : Valid p J 1 a) (vb : Valid p J 1 b)
    (vc : Valid p J 1 c) (vd : Valid p J 1 d) (z : a+b+c+d = (4:ℝ) • p) :
    ‖E a t*(E b t*(E c t*(E d t*E d t)*E c t)*E b t)*E a t - E p (8*t)‖ ≤
      (136/3)*(‖p‖+J)*(2*‖p‖+J)*J*t^3 := by
  have v : Valid p J 2 (d+d) := by
    obtain ⟨h,n⟩ := vd
    rw [one_smul,one_mul] at n
    refine ⟨by simp [h],?_⟩
    rw [two_smul,add_sub_add_comm,two_mul]
    exact (norm_add_le _ _).trans (add_le_add n n)
  have e : ‖E d t * E d t - E (d+d) t‖ ≤ 0 := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    simp only [E,smul_add,NormedSpace.exp_add_of_commute (Commute.refl (t • d)),sub_self,norm_zero,le_refl]
  obtain ⟨v1,e1⟩ := layer hj (by norm_num) ht vc v e
  obtain ⟨v2,e2⟩ := layer hj (by norm_num) ht vb v1 e1
  obtain ⟨_,e3⟩ := layer hj (by norm_num) ht va v2 e2
  have eq : a+(b+(c+(d+d)+c)+b)+a = (8:ℝ) • p := by
    rw [show (8:ℝ) = 4+4 by norm_num,add_smul,← z]
    abel
  rw [eq,show E ((8:ℝ) • p) t = E p (8*t) by simp [E,smul_smul,mul_comm]] at e3
  exact e3.trans (le_of_eq (by ring))

variable {n : ℕ}
noncomputable def tensor (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun i j => ∏ k, f k (i k) (j k)
lemma tmul (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor f * tensor g = tensor (fun k => f k * g k) := by
  ext i j
  simp only [tensor,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k z => f k (i k) z * g k z (j k))).symm
lemma tone : tensor (fun _ : Fin n => 1) = 1 := by
  ext i j
  simp [tensor,Matrix.one_apply,Finset.prod_ite_zero,funext_iff,Qubits]
lemma ph (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
lemma psq (a : Fin 4) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
lemma strH (f : Fin n → Fin 4) : (pauliString f)ᴴ = pauliString f := by
  ext i j
  simp only [pauliString,of_apply,conjTranspose_apply,star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun m => m (i k) (j k)) (ph (f k))
lemma strSq (f : Fin n → Fin 4) : pauliString f * pauliString f = 1 := by
  change tensor (fun k => pauli (f k)) * tensor (fun k => pauli (f k)) = _
  rw [tmul]; simp only [psq,tone]

noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

lemma twirl2 (a : Fin 3) :
    pauli 0 * pauli a.succ * pauli 0 + pauli 1 * pauli a.succ * pauli 1 +
    pauli 2 * pauli a.succ * pauli 2 + pauli 3 * pauli a.succ * pauli 3 = 0 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli]

noncomputable def act (g x : A) := g*x*gᴴ
lemma twirl (j : Fin n) (a : Fin 3) :
    let f := fun r => act (globalPauli n r) (localPauli n j a.succ)
    f 0 + f 1 + f 2 + f 3 = 0 := by
  intro f
  ext i l
  let c := ∏ k ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (i k) (l k)
  have step (r : Fin 4) :
      f r i l = (pauli r * pauli a.succ * pauli r) (i j) (l j) * c := by
    unfold f act globalPauli localPauli
    rw [strH]
    change (tensor (fun _ : Fin n => pauli r) * tensor (fun k => pauli ((Pi.single j a.succ : Fin n → Fin 4) k)) *
      tensor (fun _ : Fin n => pauli r)) i l = _
    rw [tmul,tmul]
    simp only [tensor,of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Pi.single_eq_same]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
    change (pauli r * (1 : Matrix (Fin 2) (Fin 2) ℂ) * pauli r) (i k) (l k) = _
    rw [mul_one,psq]
  simp only [Matrix.add_apply,step,← add_mul]
  simp only [← Matrix.add_apply,twirl2,Matrix.zero_apply,zero_mul]

lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

variable {b : Type} [Fintype b] [DecidableEq b]
lemma liftSq (f : Fin n → Fin 4) (b : Type) [Fintype b] [DecidableEq b] :
    liftSys b (pauliString f) * liftSys b (pauliString f) = 1 := by
  unfold liftSys
  rw [← mul_kronecker_mul,strSq,one_mul,one_kronecker_one]
lemma liftH (f : Fin n → Fin 4) (b : Type) [DecidableEq b] :
    (liftSys b (pauliString f))ᴴ = liftSys b (pauliString f) := by
  unfold liftSys
  rw [conjTranspose_kronecker,strH,conjTranspose_one]

lemma localBound (B : Fin n → Fin 3 → Matrix b b ℂ) :
    ‖localCoupling B‖ ≤ couplingStrength B := by
  unfold localCoupling couplingStrength
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  let f : Fin n → Fin 4 := Pi.single j a.succ
  have h : ‖liftSys b (pauliString f)‖ ≤ 1 := usmall (by rw [liftH,liftSq])
  have v := (left h ((1 : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ B j a)).trans (bn _ _)
  unfold liftSys at v
  rw [← mul_kronecker_mul,mul_one,one_mul] at v
  exact v

lemma localH (B : Fin n → Fin 3 → Matrix b b ℂ) (h : ∀ j a, (B j a).IsHermitian) :
    (localCoupling B)ᴴ = localCoupling B := by
  simp only [localCoupling,localPauli,conjTranspose_sum,conjTranspose_kronecker,strH,
    fun j a => (h j a).eq]

lemma cancelAll (B : Fin n → Fin 3 → Matrix b b ℂ) :
    let f := fun r => act (liftSys b (globalPauli n r)) (localCoupling B)
    f 0 + f 1 + f 2 + f 3 = 0 := by
  intro f
  simp only [f,act,localCoupling,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro a _
  have q := twirl j a
  unfold act at q
  simp only [liftSys,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    one_mul,mul_one,← add_kronecker]
  rw [q]
  simp

noncomputable def gen (x : A) := (-Complex.I) • x
lemma genNorm (x : A) : ‖gen x‖ = ‖x‖ := by simp [gen,norm_smul]

lemma frame {p x g : A} (hg : gᴴ = g) (gg : g*g = 1)
    (hc : Commute p g) (t : ℝ) :
    g * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • (p+x)) * gᴴ =
    E (gen (p + act g x)) t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u : Aˣ := ⟨g,g,gg,gg⟩
  rw [hg]
  have e := NormedSpace.exp_units_conj u ((-(Complex.I * (t : ℂ))) • (p+x))
  change NormedSpace.exp (g * _ * g) = g * _ * g at e
  rw [← e,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,← hc.eq,mul_assoc p,gg,mul_one]
  simp only [E,gen,act,hg,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]

lemma good {p x g : A} {J : ℝ} (hp : pᴴ = p) (hx : xᴴ = x)
    (hg : gᴴ = g) (gg : g*g = 1) (h : ‖x‖ ≤ J) :
    Valid (gen p) J 1 (gen (p + act g x)) := by
  constructor
  · have ah : (act g x)ᴴ = act g x := by simp [act,conjTranspose_mul,hx,mul_assoc]
    simp [gen,star_smul,Matrix.star_eq_conjTranspose,hp,ah,add_comm]
  · rw [one_smul,one_mul,show gen (p + act g x) - gen p = gen (act g x) by
          simp [gen,smul_add],genNorm]
    have sm := usmall (g := g) (by rw [hg,gg])
    unfold act
    rw [hg]
    exact (right sm _).trans ((left sm _).trans h)

omit [Fintype ι] [DecidableEq ι] in
lemma four {p a b c d : A} (z : a+b+c+d = 0) :
    gen (p+a)+gen (p+b)+gen (p+c)+gen (p+d) = (4:ℝ) • gen p := by
  rw [show (4:ℝ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
  unfold gen
  simp only [← smul_add]
  congr 1
  rw [show p+a+(p+b)+(p+c)+(p+d) = p+p+p+p+(a+b+c+d) by abel,z,add_zero]
end XY
open XY
theorem solution {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let D := ddPropagator H0 (localCoupling B) (xy8Frames n) (fun _ => τ)
    ‖D - freeEvol H0 (8 * τ)‖ ≤ 128 * J * β ^ 2 * τ ^ 3 + 96 * (2 * β + J) * J ^ 2 * τ ^ 3 := by
  intro J β D
  let g := fun r => liftSys b (globalPauli n r)
  let X := localCoupling B
  let f := fun r => gen (H0 + act (g r) X)
  have gh (r) : (g r)ᴴ = g r := liftH _ _
  have gs (r) : g r * g r = 1 := liftSq _ _
  have v (r) : Valid (gen H0) J 1 (f r) :=
    good hH0.eq (localH B hB) (gh r) (gs r) (localBound B)
  have hj : 0 ≤ J := (norm_nonneg _).trans (localBound B)
  have eq : f 0+f 1+f 2+f 3 = (4:ℝ) • gen H0 := four (cancelAll B)
  have bound := chain hj hτ (v 0) (v 1) (v 2) (v 3) eq
  rw [genNorm] at bound
  have fe : E (gen H0) (8*τ) = freeEvol H0 (8*τ) := by
    simp only [E,gen,freeEvol,← Complex.coe_smul,smul_smul,neg_mul,mul_comm]
  rw [fe] at bound
  let F := fun r => g r * NormedSpace.exp ((-(Complex.I * (τ : ℂ))) • (H0+X)) * (g r)ᴴ
  have ef (r) : F r = E (f r) τ := frame (gh r) (gs r) (hcomm r) τ
  have dd : D = F 0 * (F 1 * (F 2 * (F 3 * F 3) * F 2) * F 1) * F 0 := by
    unfold D ddPropagator F g X
    simp only [List.ofFn_succ,List.ofFn_zero,List.reverse_cons,List.reverse_nil,
      List.prod_append,List.prod_nil,List.prod_singleton,one_mul,mul_assoc]
    rfl
  rw [dd,ef,ef,ef,ef]
  apply bound.trans
  unfold β
  have h1 : 0 ≤ J * ‖H0‖^2 * τ^3 := by positivity
  have h2 : 0 ≤ J^2 * ‖H0‖ * τ^3 := by positivity
  have h3 : 0 ≤ J^3 * τ^3 := by positivity
  linarith only [h1,h2,h3]
