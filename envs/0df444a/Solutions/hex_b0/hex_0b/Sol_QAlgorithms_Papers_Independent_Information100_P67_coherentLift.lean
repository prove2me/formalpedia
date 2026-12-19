-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P67.coherentLift
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T21:50:54.694583+00:00
-- url     : https://prove2.me/submissions/0c6bab5e-27e7-4dc2-bafc-b3d9f1ed02ac

import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Information100.P67
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
namespace Sep
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J A B E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
abbrev Mat (X : Type*) := Matrix X X ℂ
lemma root (X : Mat I) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

def block (F : I → Mat J) : Mat (I × J) :=
  fun a b => if a.1 = b.1 then F a.1 a.2 b.2 else 0
lemma bp (F : I → Mat J) (p : ∀ i, (F i).PosSemidef) : (block F).PosSemidef := by
  let D (i : I) : Matrix (I × J) J ℂ := Matrix.of fun a j => if a.1 = i ∧ a.2 = j then 1 else 0
  have e : block F = ∑ i, D i * F i * (D i)ᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k
    · subst k; simp [block,D,Matrix.sum_apply,Matrix.mul_apply,ite_mul,mul_ite,ite_and]
    · simp [block,D,Matrix.sum_apply,Matrix.mul_apply,ite_mul,mul_ite,ite_and,h,Ne.symm h]
  rw [e]
  exact posSemidef_sum _ fun i _ => (p i).mul_mul_conjTranspose_same _
lemma bt (F : I → Mat J) : (block F).trace = ∑ i, (F i).trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,block]
def meas (P : Mat B) (R : Mat (B × E)) : Mat E :=
  fun e f => ∑ b, ∑ c, P c b * R (b,e) (c,f)
lemma mp (P : Mat B) (R : Mat (B × E)) (hp : P.PosSemidef) (hr : R.PosSemidef) :
    (meas P R).PosSemidef := by
  obtain ⟨hs,he⟩ := root P hp
  let S := cfc Real.sqrt P
  let D (i : B) : Matrix E (B × E) ℂ := Matrix.of fun e a => if e = a.2 then S i a.1 else 0
  have eq : meas P R = ∑ i, D i * R * (D i)ᴴ := by
    ext e f
    have hh : Sᴴ * S = P := by rw [hs.isHermitian.eq]; exact he
    simp only [meas,Matrix.sum_apply,Matrix.mul_apply,D,of_apply,conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite star,star_zero,zero_mul,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    conv_lhs => rw [← hh]
    simp only [Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b c =>
      ∑ i, star (S i c) * S i b * R (b,e) (c,f))]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]
  rw [eq]
  exact posSemidef_sum _ fun i _ => hr.mul_mul_conjTranspose_same _
lemma diagIso (U : Matrix (B × E) A ℂ) (h : IsIsometry U) (n : ℕ) :
    IsIsometry (dilationPower U n) := by
  ext a b
  let f := fun i : Fin n => fun j : B × E => star (U j (a i)) * U j (b i)
  have e : ∀ i, ∑ j, f i j = if a i = b i then 1 else 0 := by
    intro i
    change (Uᴴ*U) (a i) (b i) = _
    rw [show Uᴴ * U = 1 from h,one_apply]
  let g : ((Fin n → B) × (Fin n → E)) ≃ (Fin n → B × E) :=
    ⟨fun p i => (p.1 i,p.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),fun _ => rfl,fun _ => rfl⟩
  simp only [Matrix.mul_apply,conjTranspose_apply,dilationPower,star_prod,← Finset.prod_mul_distrib]
  change (∑ x, ∏ i, f i (g x i)) = _
  rw [g.sum_comp (fun z => ∏ i, f i (z i)),← Fintype.prod_sum (κ := fun _ : Fin n => B × E) f]
  simp_rw [e]
  rw [one_apply]
  split
  · subst b; simp
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
lemma mt (P : I → Mat B) (R : Mat (B × E)) (hp : ∑ i, P i = 1) :
    ∑ i, (meas (P i) R).trace = R.trace := by
  have l : ∑ i, meas (P i) R = meas (1 : Mat B) R := by
    ext e f
    conv_rhs => rw [← hp]
    simp only [Matrix.sum_apply,meas,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  rw [← trace_sum,l]
  simp [meas,Matrix.trace,Fintype.sum_prod_type,one_apply,ite_mul]
  rw [Finset.sum_comm]
lemma jp (U : Matrix (B × E) A ℂ) (h : IsIsometry U) {n : ℕ} (c : PrivateCode A B n)
    (hc : c.Valid) : IsDensityMatrix (jointOutput U c) := by
  let W := dilationPower U n
  let R := fun m => W * c.messages m * Wᴴ
  let F := fun m j => meas (c.measurement j) (R m)
  let z := (c.M : ℂ)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (Nat.cast_nonneg _)
  have he : jointOutput U c = block (fun m => z • block (F m)) := rfl
  rw [he]
  constructor
  · apply bp
    intro m
    exact (bp _ (fun j => mp _ _ (hc.2.2.1 j)
      ((hc.2.1 m).1.mul_mul_conjTranspose_same W))).smul hz
  · have tr (m : Fin c.M) : (block (F m)).trace = 1 := by
      rw [bt,show (∑ j, (F m j).trace) = (R m).trace from mt c.measurement _ hc.2.2.2]
      unfold R
      rw [trace_mul_cycle,show Wᴴ*W = 1 from diagIso U h n,Matrix.one_mul,(hc.2.1 m).2]
    have hm : (c.M:ℂ) ≠ 0 := by exact_mod_cast hc.1.ne'
    simp [bt (fun m => z • block (F m)),trace_smul,tr,z,nsmul_eq_mul,hm]

lemma left {X : Mat (I × E)} (hx : IsDensityMatrix X) : IsDensityMatrix (traceLeft X) := by
  constructor
  · have e : traceLeft X = ∑ k : I, X.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
      ext; simp [traceLeft,Matrix.sum_apply]
    rw [e]
    exact posSemidef_sum _ fun _ _ => hx.1.submatrix _
  · rw [← hx.2]
    simp only [Matrix.trace,Fintype.sum_prod_type,diag_apply,traceLeft,of_apply]
    rw [Finset.sum_comm]
def ins (X : Mat (I × E)) : Mat (I × I × E) :=
  fun a b => if a.1 = a.2.1 ∧ b.1 = b.2.1 then X (a.1,a.2.2) (b.1,b.2.2) else 0
lemma ip {X : Mat (I × E)} (hx : X.PosSemidef) : (ins X).PosSemidef := by
  let D : Mat (I × I × E) := diagonal fun a => if a.1 = a.2.1 then 1 else 0
  let f (a : I × I × E) := (a.1,a.2.2)
  have e : ins X = D * X.submatrix f f * Dᴴ := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    by_cases a : i = j <;> by_cases b : l = m <;> simp [a,b,D,ins,f,diagonal_mul,mul_diagonal,ite_and,ite_mul,mul_ite]
  rw [e]
  exact (hx.submatrix _).mul_mul_conjTranspose_same _
lemma it (X : Mat (I × E)) : (ins X).trace = X.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,ins]
lemma ia (X Y : Mat (I × E)) : ins (X+Y) = ins X + ins Y := by
  ext i j; simp [ins]; split <;> simp
lemma isu (X Y : Mat (I × E)) : ins (X-Y) = ins X - ins Y := by
  ext i j; simp [ins]; split <;> simp
def tgt (M : ℕ) (S : Mat E) : Mat (Fin M × E) := block fun _ => (M:ℂ)⁻¹ • S
lemma idt (M : ℕ) (S : Mat E) : idealJoint M S = ins (tgt M S) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [ins,tgt,block,idealJoint,ite_and,and_assoc,Matrix.smul_apply]
lemma tp {M : ℕ} (hm : 0 < M) {S : Mat E} (hs : IsDensityMatrix S) :
    IsDensityMatrix (tgt M S) := by
  refine ⟨bp _ (fun _ => hs.1.smul (show 0 ≤ (M:ℂ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _))),?_⟩
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [tgt,bt,trace_smul,hs.2,nsmul_eq_mul,hn]
lemma idealD {M : ℕ} (hm : 0 < M) {S : Mat E} (hs : IsDensityMatrix S) :
    IsDensityMatrix (idealJoint M S) := by
  rw [idt]; exact ⟨ip (tp hm hs).1,(it _).trans (tp hm hs).2⟩


end Sep

open QAlgorithms Matrix QAlgorithms.Papers.Independent.Information100.P67
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder InnerProductSpace
namespace Lift77
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {I J A B E S T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
lemma root (X : Matrix I I ℂ) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

lemma mult (X : Matrix I J ℂ) (Y : Matrix J E ℂ) (z : EuclideanSpace ℂ E) :
    toEuclideanLin (X*Y) z = toEuclideanLin X (toEuclideanLin Y z) := by
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]
lemma lin {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (f g : V →ₗ[ℂ] W) (h : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪g x,g y⟫_ℂ) :
    ∃ u : W →ₗᵢ[ℂ] W, ∀ x, u (f x) = g x := by
  let r := f.rangeRestrict
  have hr : LinearMap.range r = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨p,hp⟩ := r.exists_rightInverse_of_surjective hr
  have q (x : LinearMap.range f) : f (p x) = x := by
    have he : r (p x) = x := DFunLike.congr_fun hp x
    exact congrArg Subtype.val he
  let L := (g.comp p).isometryOfInner (by
    intro x y; simp only [LinearMap.comp_apply,← h,q]; rfl)
  refine ⟨L.extend,fun x => ?_⟩
  change L.extend (r x) = _
  rw [LinearIsometry.extend_apply]
  change g (p (r x)) = g x
  rw [← sub_eq_zero,← map_sub,← inner_self_eq_zero (𝕜 := ℂ),← h,map_sub,q]
  simp [show (r x).val = f x from rfl]
lemma gram (X Y : Matrix I J ℂ) (h : Xᴴ*X = Yᴴ*Y) :
    ∃ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ ∧ U*X = Y := by
  obtain ⟨u,hu⟩ := lin (toEuclideanLin X) (toEuclideanLin Y) (by
    intro x y
    rw [← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_right (toEuclideanLin Y),
      ← toEuclideanLin_conjTranspose_eq_adjoint,← toEuclideanLin_conjTranspose_eq_adjoint,
      ← mult,← mult,h])
  let U : Matrix I I ℂ := toEuclideanLin.symm u.toLinearMap
  have e : toEuclideanLin U = u.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U,Matrix.mem_unitaryGroup_iff'.mpr ?_,?_⟩
  · apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [star_eq_conjTranspose,mult,toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right,e]
    simpa [toEuclideanLin_apply] using u.inner_map_map y x
  · apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,e]
    exact hu x

section
lemma cancel (P : Matrix J I ℂ) (h : Pᴴ*P = 1) (A B : Matrix I E ℂ) :
    (P*A)ᴴ*(P*B) = Aᴴ*B := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Pᴴ,h,Matrix.mul_one]
lemma align (X P : Matrix J I ℂ) (hp : Pᴴ*P = 1) (Y : Matrix I I ℂ) (hy : Y.PosSemidef) :
    ∃ Z : Matrix J I ℂ, Zᴴ*Z = Y ∧ (Xᴴ*Z).trace.re = rootFidelity (Xᴴ*X) Y := by
  let H := cfc Real.sqrt (Xᴴ*X)
  let K := cfc Real.sqrt Y
  let R := cfc Real.sqrt (H*Y*H)
  obtain ⟨ha,hb⟩ := root _ (posSemidef_conjTranspose_mul_self X)
  obtain ⟨hc,hd⟩ := root _ hy
  have h : Hᴴ = H := ha.isHermitian.eq
  have g : Kᴴ*K = Y := by rw [hc.isHermitian.eq]; exact hd
  have hr : (H*Y*H).PosSemidef := by simpa only [h] using hy.mul_mul_conjTranspose_same H
  obtain ⟨he,hf⟩ := root _ hr
  obtain ⟨U,hu,eu⟩ := gram (P*H) X (by rw [cancel P hp,h]; exact hb)
  obtain ⟨V,hv,ev⟩ := gram (P*(K*H)) (P*R) (by
    rw [cancel P hp,cancel P hp,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Kᴴ,g,h,he.isHermitian.eq,hf])
  refine ⟨U*(V*(P*K)),?_,?_⟩
  · rw [cancel U hu.1,cancel V hv.1,cancel P hp,g]
  · have e : Xᴴ = (U*(P*H))ᴴ := congrArg _ eu.symm
    change (Xᴴ * _).trace.re = R.trace.re
    rw [e,cancel U hu.1,conjTranspose_mul,h,Matrix.mul_assoc H,trace_mul_comm H,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc,ev,← Matrix.mul_assoc,hp,Matrix.one_mul]
lemma inc (f : I ↪ J) : ∃ P : Matrix J I ℂ, Pᴴ*P = 1 := by
  refine ⟨Matrix.of fun j i => if f i = j then 1 else 0,?_⟩
  ext a b
  simp [Matrix.mul_apply,ite_mul,mul_ite,one_apply,eq_comm]
open scoped Matrix.Norms.L2Operator
lemma compactU (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have e : (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) =
      {U | Uᴴ * U = 1} := by ext U; exact Matrix.mem_unitaryGroup_iff'
  rw [e]
  refine (isCompact_closedBall (0 : Matrix I I ℂ) 1).of_isClosed_subset
    (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const) ?_
  intro U h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary (show U ∈ unitary (Matrix I I ℂ) from
    Matrix.mem_unitaryGroup_iff'.mpr h)).le

end

section
variable {M : ℕ}
abbrev Key (M : ℕ) (S T : Type*) := Fin M × S × Fin M × T
def unroll (X : Matrix (S × T) (Fin M × Fin M × E) ℂ) : Matrix (Key M S T) E ℂ :=
  fun a e => star (X (a.2.1,a.2.2.2) (a.1,a.2.2.1,e))
lemma rolltr (X Y : Matrix (S × T) (Fin M × Fin M × E) ℂ) :
    ((unroll Y)ᴴ * unroll X).trace = (Xᴴ * Y).trace := by
  let e : (E × Key M S T) ≃ ((Fin M × Fin M × E) × (S × T)) :=
    ⟨fun ⟨e,i,s,j,t⟩ => ((i,j,e),s,t),fun ⟨⟨i,j,e⟩,s,t⟩ => (e,i,s,j,t),fun _ => rfl,fun _ => rfl⟩
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,unroll,star_star]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => mul_comm _ _
def colK (u : Fin M → Matrix (S × T) (S × T) ℂ) : Matrix (Key M S T) (S × T) ℂ :=
  fun a k => if a.1 = a.2.2.1 then u a.1 (a.2.1,a.2.2.2) k else 0
lemma colP (u : Fin M → Matrix (S × T) (S × T) ℂ) :
    privacyTest u = (M:ℂ)⁻¹ • (colK u * (colK u)ᴴ) := by
  ext ⟨i,s,j,t⟩ ⟨m,p,n,q⟩
  by_cases a : i = j <;> by_cases b : m = n <;>
    simp [privacyTest,colK,Matrix.smul_apply,Matrix.mul_apply,a,b]
lemma colG (u : Fin M → Matrix (S × T) (S × T) ℂ) (h : ∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) :
    (colK u)ᴴ * colK u = (M:ℂ) • (1 : Matrix (S × T) (S × T) ℂ) := by
  have eq : (colK u)ᴴ * colK u = ∑ i, (u i)ᴴ * u i := by
    ext a b
    simp [colK,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  rw [eq]; simp [show ∀ i, (u i)ᴴ * u i = 1 from fun i => (h i).1, Nat.cast_smul_eq_nsmul]
lemma slices (Z : Matrix (S × T) (Fin M × Fin M × E) ℂ) (σ : Matrix E E ℂ)
    (h : Zᴴ*Z = idealJoint M σ) (hm : 0 < M) :
    ∃ u : Fin M → Matrix (S × T) (S × T) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∃ Q : Matrix (S × T) E ℂ, unroll Z = colK u * Q := by
  let A := fun i : Fin M => Matrix.of fun k : S × T => fun e : E => star (Z k (i,i,e))
  let o : Fin M := ⟨0,hm⟩
  have g (i : Fin M) : (A o)ᴴ*A o = (A i)ᴴ*A i := by
    ext e f
    have l : ∀ j : Fin M, ((A j)ᴴ*A j) e f = (Zᴴ*Z) (j,j,f) (j,j,e) := by
      intro j; simp [Matrix.mul_apply,A,mul_comm]
    rw [l,l,h]; simp [idealJoint]
  choose u hu he using fun i => gram (A o) (A i) (g i)
  refine ⟨u,hu,A o,?_⟩
  ext ⟨i,s,j,t⟩ e
  by_cases a : i = j
  · subst j
    have q := congrArg (fun X : Matrix (S × T) E ℂ => X (s,t) e) (he i).symm
    simpa [unroll,colK,A,Matrix.mul_apply] using q
  · have z := congrArg (fun X : Matrix _ _ ℂ => (X (i,j,e) (i,j,e)).re) h
    simp only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,
      ← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re,idealJoint,if_neg
        (show ¬(i = j ∧ i = j ∧ i = i) by simp [a]),Complex.zero_re] at z
    simp [a] at z
    have l := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (Z k (i,j,e)))).mp z (s,t) (Finset.mem_univ _)
    simp [unroll,colK,a,Matrix.mul_apply,Complex.normSq_eq_zero.mp l]
lemma cs (P : Matrix I I ℂ) (V W : Matrix I J ℂ)
    (hp : Pᴴ = P) (hh : P*P=P) (hw : P*W=W) (hn : (Wᴴ*W).trace = 1) :
    (Wᴴ*V).trace.re ^ 2 ≤ (P*(V*Vᴴ)).trace.re := by
  let r := (Wᴴ*V).trace.re
  have q := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P*V-(r:ℂ) • W)).trace_nonneg).1
  have e : Wᴴ*P = Wᴴ := by simpa [hp] using congrArg Matrix.conjTranspose hw
  have t : (Vᴴ*W).trace.re = r := by
    have a := trace_conjTranspose (Wᴴ*V)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at a
    rw [a]; rfl
  rw [conjTranspose_sub,conjTranspose_mul,hp,conjTranspose_smul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ P P,hh,
    Matrix.mul_smul,Matrix.mul_assoc Vᴴ P W,hw,Matrix.smul_mul,← Matrix.mul_assoc Wᴴ,e,
    Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_sub,trace_sub,trace_smul,trace_smul,
    trace_smul,trace_smul,hn,Matrix.mul_assoc,trace_mul_comm Vᴴ,Matrix.mul_assoc] at q
  simp only [Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.star_def,Complex.conj_ofReal,mul_one,zero_mul,sub_zero,t] at q
  change r^2 ≤ _
  unfold r at *
  linarith
lemma project (hm : 0 < M) (u : Fin M → Matrix (S × T) (S × T) ℂ)
    (h : ∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) (Q : Matrix (S × T) E ℂ) :
    (privacyTest u)ᴴ = privacyTest u ∧ privacyTest u * privacyTest u = privacyTest u ∧
    privacyTest u * (colK u * Q) = colK u * Q := by
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have a : privacyTest u * colK u = colK u := by
    rw [colP,Matrix.smul_mul,Matrix.mul_assoc,colG u h,Matrix.mul_smul,Matrix.mul_one,inv_smul_smul₀ hn]
  refine ⟨?_,?_,by rw [← Matrix.mul_assoc,a]⟩
  · simp [colP,conjTranspose_smul]
  · conv_lhs => rhs; rw [colP]
    rw [Matrix.mul_smul,← Matrix.mul_assoc,a,← colP]

end

section
lemma stateTr (v : EuclideanSpace ℂ I) (h : (pureDensity v).trace = 1) : IsState v := by
  have a := congrArg Complex.re h
  simp only [pureDensity,Matrix.trace,diag_apply,of_apply,Complex.re_sum,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,← EuclideanSpace.norm_sq_eq,Complex.one_re] at a
  unfold IsState
  nlinarith [norm_nonneg v]
lemma purify (X : Matrix I I ℂ) (hx : IsDensityMatrix X) :
    ∃ v : EuclideanSpace ℂ (Fin (Fintype.card I) × I),
      IsState v ∧ traceLeft (pureDensity v) = X := by
  let f := Fintype.equivFin I
  let H := cfc Real.sqrt X
  let v : EuclideanSpace ℂ (Fin (Fintype.card I) × I) :=
    WithLp.toLp 2 fun p => H p.2 (f.symm p.1)
  have he : traceLeft (pureDensity v) = X := by
    have eq : H * Hᴴ = X := by rw [(Sep.root _ hx.1).1.isHermitian.eq]; exact (Sep.root _ hx.1).2
    apply Eq.trans _ eq
    ext i j
    simp only [traceLeft,pureDensity,of_apply,v,WithLp.ofLp_toLp,Matrix.mul_apply,conjTranspose_apply]
    exact f.symm.sum_comp fun k => H i k * star (H j k)
  refine ⟨v,stateTr _ ?_,he⟩
  rw [← hx.2,← he]
  simp only [Matrix.trace,diag_apply,traceLeft,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
def amp (W : Matrix (B × E) A ℂ) (P : Matrix B B ℂ)
    (v : EuclideanSpace ℂ (I × A)) (e : E) (k : I) (j : B) :=
  ∑ b, ∑ a, (cfc Real.sqrt P) j b * W (b,e) a * v (k,a)
lemma prodAmp (W : Matrix (B × E) A ℂ) (P : Matrix B B ℂ) (hp : P.PosSemidef)
    (v : EuclideanSpace ℂ (I × A)) (e f : E) :
    (∑ k, ∑ j, amp W P v e k j * star (amp W P v f k j)) =
    Sep.meas P (W * traceLeft (pureDensity v) * Wᴴ) e f := by
  let C := Matrix.of fun a k => v (k,a)
  let H := cfc Real.sqrt P
  let F := fun z : E => Matrix.of fun b k => (W*C) (b,z) k
  have a (z : E) (k : I) (j : B) : amp W P v z k j = (H * F z) j k := by
    simp [amp,F,C,H,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  have b : C*Cᴴ = traceLeft (pureDensity v) := by
    ext i j; simp [C,Matrix.mul_apply,traceLeft,pureDensity]
  have c : Hᴴ * H = P := by rw [(Sep.root P hp).1.isHermitian.eq]; exact (Sep.root P hp).2
  have d : F e * (F f)ᴴ = Matrix.of fun i j =>
      (W * traceLeft (pureDensity v) * Wᴴ) (i,e) (j,f) := by
    rw [← b,← Matrix.mul_assoc,Matrix.mul_assoc (W*C),← conjTranspose_mul]
    ext i j; simp [F,Matrix.mul_apply,mul_comm]
  have t : (∑ k, ∑ j, amp W P v e k j * star (amp W P v f k j)) =
      ((H * F f)ᴴ * (H * F e)).trace := by
    simp [Matrix.trace,Matrix.mul_apply,a,mul_comm]
  rw [t,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Hᴴ,c,trace_mul_cycle,d]
  simp [Matrix.trace,Matrix.mul_apply,Sep.meas,mul_comm]
variable {M r t n : ℕ}
def lab (w : Fin M → Fin M → E → Fin r → B → ℂ) :
    EuclideanSpace ℂ ((Fin M × ((Fin M × Fin r) ×
      (Fin M × ((Fin M × B) × Option (Fin t)))) ) × E) :=
  WithLp.toLp 2 fun z =>
    if z.1.2.1.1 = z.1.1 ∧ z.1.2.2.2.1.1 = z.1.2.2.1 ∧ z.1.2.2.2.2 = none then
      ((Real.sqrt M)⁻¹ : ℂ) * w z.1.1 z.1.2.2.1 z.2 z.1.2.1.2 z.1.2.2.2.1.2
    else 0
lemma labels (w : Fin M → Fin M → E → Fin r → B → ℂ)
    (i j k l : Fin M) (e f : E) :
    coherentClassicalMarginal (lab (t := t) w) (i,j,e) (k,l,f) =
    if i = k then (M:ℂ)⁻¹ * (if j = l then
      ∑ a, ∑ b, w i j e a b * star (w i j f a b) else 0) else 0 := by
  have d : ((Real.sqrt M)⁻¹ : ℂ) * ((Real.sqrt M)⁻¹ : ℂ) = (M:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg M),Complex.ofReal_natCast]
  by_cases h : i = k <;> by_cases g : j = l
  · subst k; subst l
    simp [lab,coherentClassicalMarginal,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite,
      Fintype.sum_option,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← d]; ring
  all_goals
    simp [lab,coherentClassicalMarginal,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite,
      Fintype.sum_option,h,g,eq_comm]
lemma marginal (U : Matrix (B × E) A ℂ) (c : PrivateCode A B n) (hc : c.Valid)
    (p : Fin c.M → EuclideanSpace ℂ (Fin r × (Fin n → A)))
    (hp : ∀ i, IsState (p i) ∧ traceLeft (pureDensity (p i)) = c.messages i) :
    coherentClassicalMarginal (coherentCodeKet U c r t p) = jointOutput U c := by
  let w := fun i j => amp (dilationPower U n) (c.measurement j) (p i)
  have h : coherentCodeKet U c r t p = lab (t := t) w := rfl
  rw [h]
  ext ⟨i,j,e⟩ ⟨k,l,f⟩
  rw [labels]
  simp only [w,prodAmp _ _ (hc.2.2.1 j), (hp i).2]
  rfl

end

section
variable {M : ℕ}
def mat (v : EuclideanSpace ℂ (Key M S T × E)) : Matrix (Key M S T) E ℂ :=
  fun i e => v (i,e)
def shield (v : EuclideanSpace ℂ (Key M S T × E)) : Matrix (S × T) (Fin M × Fin M × E) ℂ :=
  fun k a => star (v ((a.1,k.1,a.2.1,k.2),a.2.2))
lemma links (v : EuclideanSpace ℂ (Key M S T × E)) :
    (shield v)ᴴ * shield v = coherentClassicalMarginal v ∧ unroll (shield v) = mat v ∧
    mat v * (mat v)ᴴ = traceRight (pureDensity v) := by
  refine ⟨?_,?_,?_⟩
  · ext; simp [shield,Matrix.mul_apply,Fintype.sum_prod_type,coherentClassicalMarginal]
  · ext; simp [unroll,shield,mat]
  · ext; simp [mat,Matrix.mul_apply,traceRight,pureDensity]
lemma normal (v : EuclideanSpace ℂ (Key M S T × E)) (h : (coherentClassicalMarginal v).trace = 1) :
    IsState v := by
  obtain ⟨a,b,c⟩ := links v
  apply stateTr
  rw [← h,← a,← rolltr,b,trace_mul_comm,c]
  simp [traceRight,Matrix.trace,Fintype.sum_prod_type]
lemma single (hm : 0 < M) (v : EuclideanSpace ℂ (Key M S T × E))
    (p : (Fin M × Fin M × E) ↪ (S × T)) (σ : Matrix E E ℂ) (hs : IsDensityMatrix σ) :
    ∃ u : Fin M → Matrix (S × T) (S × T) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) ∧
    squaredFidelity (coherentClassicalMarginal v) (idealJoint M σ) ≤
      (privacyTest u * traceRight (pureDensity v)).trace.re := by
  obtain ⟨a,b,c⟩ := links v
  obtain ⟨P,hp⟩ := inc p
  obtain ⟨Z,hz,he⟩ := align (shield v) P hp _ (Sep.idealD hm hs).1
  obtain ⟨u,hu,Q,hQ⟩ := slices Z σ hz hm
  obtain ⟨h1,h2,h3⟩ := project hm u hu Q
  refine ⟨u,hu,?_⟩
  rw [← hQ] at h3
  have g := cs (privacyTest u) (unroll (shield v)) (unroll Z) h1 h2 h3
    (by rw [rolltr,hz]; exact (Sep.idealD hm hs).2)
  rw [rolltr,he,a,b,c] at g
  exact g
set_option maxHeartbeats 90000
lemma maxmat [Nonempty I] (f : (Fin M → Matrix I I ℂ) → ℝ) (hf : Continuous f) :
    ∃ u : Fin M → Matrix I I ℂ, (∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∀ w : Fin M → Matrix I I ℂ, (∀ i, w i ∈ Matrix.unitaryGroup _ ℂ) → f w ≤ f u := by
  letI : CompactSpace (Matrix.unitaryGroup I ℂ) := compactU I
  let F : (Fin M → Matrix.unitaryGroup I ℂ) → Fin M → Matrix I I ℂ := fun u i => (u i).val
  have c : Continuous F := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  obtain ⟨u,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hf.comp c).continuousOn
  refine ⟨F u,fun i => (u i).property,fun w hw => ?_⟩
  let v : Fin M → Matrix.unitaryGroup I ℂ := fun i => ⟨w i,hw i⟩
  exact h (Set.mem_univ v)
lemma best [Nonempty S] [Nonempty T] (v : EuclideanSpace ℂ (Key M S T × E)) :
    ∃ u : Fin M → Matrix (S × T) (S × T) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∀ w : Fin M → Matrix (S × T) (S × T) ℂ, (∀ i, w i ∈ Matrix.unitaryGroup _ ℂ) →
        (privacyTest w * traceRight (pureDensity v)).trace.re ≤
          (privacyTest u * traceRight (pureDensity v)).trace.re := by
  let D := Fin M → Matrix (S × T) (S × T) ℂ
  have hc : Continuous (fun u : D => privacyTest u) := by
    apply continuous_matrix
    intro i j
    simp only [privacyTest]
    split
    · have a (k : Fin M) : Continuous (fun u : D => u k) := continuous_apply k
      exact continuous_const.mul (((a i.1).matrix_mul (a j.1).matrix_conjTranspose).matrix_elem _ _)
    · exact continuous_const
  have h := hc.matrix_mul (continuous_const (y := traceRight (pureDensity v)))
  exact maxmat (fun u : D => (privacyTest u * traceRight (pureDensity v)).trace.re)
    (Complex.continuous_re.comp h.matrix_trace)

end

end Lift77
variable {A B E R S T X C Y G1 G2 : Type*}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

variable [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

variable [Fintype Y] [DecidableEq Y] [Fintype G1] [DecidableEq G1]

variable [Fintype G2] [DecidableEq G2]

theorem solution [Nonempty A] [Nonempty B] [Nonempty E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) {n : ℕ}
    (code : PrivateCode A B n) (hc : code.Valid) :
    ∃ r : ℕ, 0 < r ∧ ∃ pur : Fin code.M → EuclideanSpace ℂ (Fin r × (Fin n → A)),
      (∀ m, IsState (pur m) ∧ traceLeft (pureDensity (pur m)) = code.messages m) ∧
      ∃ t : ℕ, ∃ twist : Fin code.M →
        Matrix ((Fin code.M × Fin r) × ((Fin code.M × (Fin n → B)) × Option (Fin t)))
          ((Fin code.M × Fin r) × ((Fin code.M × (Fin n → B)) × Option (Fin t))) ℂ,
        (∀ m, twist m ∈ Matrix.unitaryGroup _ ℂ) ∧
        let psi := coherentCodeKet U code r t pur
        IsState psi ∧ coherentClassicalMarginal psi = jointOutput U code ∧
        optimizedFidelity U code ≤
          (privacyTest twist * traceRight (pureDensity psi)).trace.re := by
  let r := Fintype.card (Fin n → A)
  let t := Fintype.card (Fin n → E)
  have hr : 0 < r := Fintype.card_pos
  letI : NeZero code.M := ⟨hc.1.ne'⟩
  letI : NeZero r := ⟨hr.ne'⟩
  choose p hp using fun i => Lift77.purify _ (hc.2.1 i)
  let v := coherentCodeKet U code r t p
  have hv : coherentClassicalMarginal v = jointOutput U code := Lift77.marginal U code hc p hp
  have hn := Lift77.normal v (hv.symm ▸ (Sep.jp U hU code hc).2)
  obtain ⟨u,hu,hmax⟩ := Lift77.best v
  refine ⟨r,hr,p,hp,t,u,hu,hn,hv,?_⟩
  let f := Fintype.equivFin (Fin n → E)
  let d : Fin n → B := Classical.arbitrary _
  let g : (Fin code.M × Fin code.M × (Fin n → E)) ↪
      ((Fin code.M × Fin r) × ((Fin code.M × (Fin n → B)) × Option (Fin t))) :=
    ⟨fun a => ((a.1,0),(a.2.1,d),some (f a.2.2)),by
      rintro ⟨i,j,e⟩ ⟨k,l,b⟩ h
      simpa using h⟩
  apply csSup_le
  · let σ := environmentMarginal U code
    have hs : IsDensityMatrix σ := Sep.left (Sep.left (Sep.jp U hU code hc))
    exact ⟨_,σ,hs,rfl⟩
  · rintro _ ⟨σ,hs,rfl⟩
    obtain ⟨w,hw,h⟩ := Lift77.single hc.1 v g σ hs
    rw [hv] at h
    exact h.trans (hmax w hw)

end
