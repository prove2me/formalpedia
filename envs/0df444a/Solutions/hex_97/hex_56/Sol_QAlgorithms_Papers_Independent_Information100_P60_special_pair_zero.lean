-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.special_pair_zero
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:46.974732+00:00
-- url     : https://prove2.me/submissions/ae3d889e-2e09-4d68-a137-a4f92cb3da76

import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ
private def expect {n} (X : M n) (v : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (v i) * X i j * v j

private theorem phase (z : ℂ) : ∃ q : ℂ, ‖q‖=1 ∧ conj q*z+conj z*q=0 := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  refine ⟨Complex.I*z/‖z‖,by simp [hz],?_⟩
  simp only [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

/-- Choose unit phases so the off-diagonal contribution cancels. -/
private theorem flat {n} (X : M n) (hx : X.IsHermitian) :
    ∃ v : Fin n → ℂ, (∀ i, ‖v i‖=1) ∧ expect X v = X.trace := by
  induction n with
  | zero => exact ⟨fun _ => 1,fun _ => by simp,by simp [expect,trace]⟩
  | succ n ih =>
    let Y := X.submatrix Fin.succ Fin.succ
    obtain ⟨v,hv,he⟩ := ih Y (hx.submatrix _)
    let z := ∑ j, X 0 j.succ*v j
    obtain ⟨q,hq,hz⟩ := phase z
    have cq : conj q*q=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hq]; norm_num
    have z' : ∑ i, conj (v i)*X i.succ 0=conj z := by
      simp only [z,map_sum,map_mul,show ∀ i : Fin n, conj (X 0 i.succ)=X i.succ 0 from fun i => hx.apply _ _]
      simp only [mul_comm]
    refine ⟨Fin.cons q v,fun i => Fin.cases hq hv i,?_⟩
    simp only [expect,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib,trace,diag_apply]
    change conj q*X 0 0*q + (∑ i,conj (v i)*X i.succ 0*q) +
      ((∑ j,conj q*X 0 j.succ*v j)+expect Y v)=X 0 0 + Y.trace
    rw [he,← Finset.sum_mul,z']
    have e : (∑ j : Fin n,conj q*X 0 j.succ*v j)=conj q*z := by simp [z,Finset.mul_sum,mul_assoc]
    rw [e]; linear_combination hz + X 0 0*cq

private theorem column {n} (v : Fin (n+1) → ℂ) (hv : ∀ i, ‖v i‖=1) :
    ∃ P : U (n+1), ∀ i, (P : M _) i 0 = v i / (Real.sqrt (n+1) : ℝ) := by
  let x : EuclideanSpace ℂ (Fin (n+1)) := WithLp.toLp 2 (fun i => v i / (Real.sqrt (n+1) : ℝ))
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hn' := Real.sq_sqrt hn.le
  have hnorm : ‖x‖=1 := by
    have e := PiLp.norm_sq_eq_of_L2 _ x
    change ‖x‖^2= ∑ i, ‖v i / (Real.sqrt (n+1) : ℝ)‖^2 at e
    simp [hv,hn',hn.ne'] at e
    rcases e with h | h <;> linarith [norm_nonneg x]
  let f : Fin (n+1) → EuclideanSpace ℂ (Fin (n+1)) := fun _ => x
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict f) := by
    rw [orthonormal_subsingleton_iff]; exact fun _ => hnorm
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) ho
  refine ⟨⟨_,(EuclideanSpace.basisFun _ ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩,fun i => ?_⟩
  change b 0 i=_
  rw [hb 0 (by simp)]

/-- The matrix of an operator in the basis formed by the columns of P. -/
def pull {n} (P : U n) (X : M n) := (P : M n)ᴴ*X*(P : M n)
private theorem pull_trace {n} (P : U n) (X : M n) : (pull P X).trace=X.trace := by
  unfold pull; rw [trace_mul_cycle,show (P:M n)*(P:M n)ᴴ=1 from Unitary.coe_mul_star_self _,one_mul]
private theorem pull_herm {n} (P : U n) {X : M n} (hx : X.IsHermitian) : (pull P X).IsHermitian := by
  unfold pull; exact isHermitian_conjTranspose_mul_mul _ hx
private theorem pull_mul {n} (P Q : U n) (X : M n) : pull (P*Q) X=pull Q (pull P X) := by
  unfold pull; change ((P:M n)*(Q:M n))ᴴ*X*((P:M n)*(Q:M n))=_
  simp only [conjTranspose_mul,Matrix.mul_assoc]

private theorem first {n} (A B : M (n+1)) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ta : A.trace=0) (tb : B.trace=0) :
    ∃ P : U (n+1), pull P A 0 0=0 ∧ pull P B 0 0=0 := by
  let U₀ := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin (n+1) → ℂ)
  have hD : pull U₀ A=D := by
    simpa only [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,U₀,pull,D,star_eq_conjTranspose,conjTranspose_conjTranspose] using ha.conjStarAlgAut_star_eigenvectorUnitary
  let C := pull U₀ B
  obtain ⟨v,hv,hb'⟩ := flat C (pull_herm _ hb)
  obtain ⟨P,hp⟩ := column v hv
  let s : ℂ := (Real.sqrt (n+1) : ℝ)
  have eval (X : M (n+1)) : pull P X 0 0 = expect X v / (s*s) := by
    simp only [pull,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,hp,map_div₀,
      Complex.conj_ofReal,Finset.sum_mul]
    unfold expect; rw [Finset.sum_comm]
    simp only [s,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hd : expect D v=D.trace := by
    have e (i) : conj (v i)*v i=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]; norm_num
    simp [expect,D,diagonal_apply,trace,diag, mul_right_comm _ _ (v _),e]
  have td : D.trace=0 := hD ▸ (pull_trace U₀ A).trans ta
  have tc : C.trace=0 := (pull_trace U₀ B).trans tb
  exact ⟨U₀*P,by rw [pull_mul,hD,eval,hd,td,zero_div],by rw [pull_mul,show pull U₀ B=C from rfl,eval,hb',tc,zero_div]⟩

private def extend {n} (L : M n) : M (n+1) :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (L i))
private theorem extend_star {n} (L : M n) : (extend L)ᴴ=extend Lᴴ := by
  ext i j; change star (extend L j i) = extend Lᴴ i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [conjTranspose_apply,extend,Fin.cons_zero,Fin.cons_succ,star_one,star_zero]
private theorem extend_mul {n} (L K : M n) : extend L*extend K=extend (L*K) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [extend,Matrix.mul_apply]
private theorem extend_one (n : ℕ) : extend (1:M n)=1 := by
  ext i j; refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [extend,one_apply,Ne.symm (Fin.succ_ne_zero _)]
private def liftU {n} (U₀ : U n) : U (n+1) :=
  ⟨extend (U₀:M n),by
    constructor
    · change (extend (U₀:M n))ᴴ*extend (U₀:M n)=1
      rw [extend_star,extend_mul,show (U₀:M n)ᴴ*(U₀:M n)=1 from Unitary.coe_star_mul_self _,extend_one]
    · change extend (U₀:M n)*(extend (U₀:M n))ᴴ=1
      rw [extend_star,extend_mul,show (U₀:M n)*(U₀:M n)ᴴ=1 from Unitary.coe_mul_star_self _,extend_one]⟩

private theorem lift_diag {n} (V : U n) (X : M (n+1)) (i : Fin (n+1)) :
    pull (liftU V) X i i = Fin.cons (α := fun _ => ℂ) (X 0 0) (fun j => pull V (X.submatrix Fin.succ Fin.succ) j j) i := by
  cases i using Fin.cases <;> simp only [pull,Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_succ,submatrix_apply] <;> simp [liftU,extend]

/-- Two traceless Hermitian matrices admit a common orthonormal basis in which
all diagonal entries of both matrices vanish. -/
theorem simultaneous_hollow {n} (A B : M n) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ta : A.trace=0) (tb : B.trace=0) :
    ∃ P : U n, (∀ i, pull P A i i=0) ∧ (∀ i, pull P B i i=0) := by
  induction n with
  | zero => exact ⟨1,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨P,ap,bp⟩ := first A B ha hb ta tb
    have tr (X : M (n+1)) (h₀ : pull P X 0 0=0) (ht : X.trace=0) :
        ((pull P X).submatrix Fin.succ Fin.succ).trace=0 := by
      have h := (pull_trace P X).trans ht
      simpa only [trace,diag,Fin.sum_univ_succ,h₀,zero_add,submatrix_apply] using h
    obtain ⟨Q,aq,bq⟩ := ih _ _ ((pull_herm P ha).submatrix _) ((pull_herm P hb).submatrix _) (tr A ap ta) (tr B bp tb)
    refine ⟨P*liftU Q,?_,?_⟩ <;> intro i <;> rw [pull_mul,lift_diag]
    · exact Fin.cases ap aq i
    · exact Fin.cases bp bq i

end JointHollow
end

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
theorem clock : ∃ V : unitaryGroup (Fin 3) ℂ, ∀ X : Matrix (Fin 3) (Fin 3) ℂ, (∀ i, X i i=0) →
    X+(V:Matrix _ _ ℂ)*X*(V:Matrix _ _ ℂ)ᴴ+(V:Matrix _ _ ℂ)ᴴ*X*(V:Matrix _ _ ℂ)=0 := by
  let w := Complex.exp (2*Real.pi*Complex.I/3)
  have hp : IsPrimitiveRoot w 3 := by simpa [w] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hu : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hp.norm'_eq_one (by decide)]; norm_num
  have hs : 1+w+w^2=0 := by simpa [Finset.sum_range_succ] using hp.geom_sum_eq_zero (by decide)
  have h2 : w*w=conj w := by
    linear_combination conj w*hp.pow_eq_one - w^2*hu
  have h2' : conj w*conj w=w := by simpa using congrArg (fun z : ℂ => conj z) h2
  let t : Fin 3 → ℂ := ![1,w,conj w]
  let D := diagonal t
  have du : Dᴴ*D=1 := by
    rw [show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,diagonal_mul_diagonal]
    have h i : conj (t i)*t i=1 := by fin_cases i <;> simp [t,mul_comm,hu]
    ext i j; simp [diagonal_apply,h,one_apply]
  refine ⟨⟨D,du,mul_eq_one_comm.mp du⟩,fun X hx => ?_⟩
  change X+D*X*Dᴴ+Dᴴ*X*D=0
  have hsum : 1+w+conj w=0 := by simpa only [pow_two,h2] using hs
  have off (i j : Fin 3) (hij : i≠j) : 1 + t i*conj (t j)+conj (t i)*t j=0 := by
    fin_cases i <;> fin_cases j <;> simp_all [t,add_comm,add_left_comm,add_assoc]
  ext i j
  simp only [Matrix.add_apply,show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,D,diagonal_mul,mul_diagonal,Matrix.zero_apply]
  by_cases e : i=j
  · subst j; simp [hx]
  · linear_combination X i j*off i j e
end JointHollow
end

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
private abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ
private abbrev rot (P : unitaryGroup (Fin 3) ℂ) := Unitary.conjStarAlgAut ℂ M₃ P

theorem joint_cancellation (A B : M₃) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace=0) (htB : B.trace=0) :
    ∃ W : unitaryGroup (Fin 3) ℂ, ∀ X ∈ ({A,B} : Set M₃),
    X+(W:M₃)*X*(W:M₃)ᴴ+(W:M₃)ᴴ*X*(W:M₃)=0 := by
  obtain ⟨P,pa,pb⟩ := simultaneous_hollow A B hA hB htA htB
  obtain ⟨V,hv⟩ := clock
  let W := P*V*P⁻¹
  refine ⟨W,fun X hx => ?_⟩
  let Y := (P:M₃)ᴴ*X*(P:M₃)
  have hy : ∀ i, Y i i=0 := by rcases hx with h | h <;> subst X <;> assumption
  have c : Y+rot V Y+rot V⁻¹ Y=0 := by
    change Y+_+(V:M₃)ᴴ*Y*((V:M₃)ᴴ)ᴴ=0
    rw [conjTranspose_conjTranspose]; exact hv Y hy
  have ey : Y=rot P⁻¹ X := by change _=(P:M₃)ᴴ*X*((P:M₃)ᴴ)ᴴ; rw [conjTranspose_conjTranspose]
  have z := congrArg (rot P) c
  change rot P (Y+rot V Y+rot V⁻¹ Y)=rot P 0 at z
  rw [ey] at z
  simp only [map_add,map_zero,← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel] at z
  have wi : P*(V⁻¹*P⁻¹)=W⁻¹ := by simp [W,mul_assoc]
  have wv : P*(V*P⁻¹)=W := (mul_assoc _ _ _).symm
  rw [wi,wv] at z
  have id : rot 1 X=X := by simp [rot]
  rw [id] at z
  change X+_+(W:M₃)ᴴ*X*(W:M₃)=0
  change X+_+(W:M₃)ᴴ*X*((W:M₃)ᴴ)ᴴ=0 at z
  simpa only [rot,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_conjTranspose] using z
end JointHollow
end


noncomputable section
open Matrix QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ComplexConjugate
namespace QutritCriterion
local notation "M" => Mat (Fin 3)

private def word (A B : M) := (A^2*B^2*A*B).trace

private theorem chi_words (A B : M) : chi A B = word A B - word B A := trace_sub _ _

private theorem word_transpose (A B : M) : word Aᵀ Bᵀ = word B A := by
  unfold word
  rw [← trace_transpose (Aᵀ^2 * Bᵀ^2 * Aᵀ * Bᵀ)]
  simp only [transpose_mul,transpose_pow,transpose_transpose]
  calc
    _ = ((B*A)*(B^2*A^2)).trace := by rw [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

private theorem word_conj (U : unitaryGroup (Fin 3) ℂ) (A B : M) :
    word ((U:M)*A*(U:M)ᴴ) ((U:M)*B*(U:M)ᴴ) = word A B := by
  let F := Unitary.conjStarAlgAut ℂ M U
  change word (F A) (F B)=_
  unfold word
  rw [← map_pow,← map_pow,← map_mul,← map_mul,← map_mul]
  change ((U:M)*_*(U:M)ᴴ).trace=_
  rw [trace_mul_cycle,show (U:M)ᴴ*(U:M)=1 from Unitary.coe_star_mul_self _,one_mul]

theorem necessary (A B : M) (h : JointUET A B) : chi A B = 0 := by
  obtain ⟨U,ha,hb⟩ := h
  have e := word_conj U A B
  rw [ha,hb,word_transpose] at e
  exact (chi_words A B).trans (sub_eq_zero.mpr e.symm)

theorem diagonal_invariant (a : Fin 3 → ℂ) (B : M) :
    chi (diagonal a) B =
    (a 0-a 1)*(a 1-a 2)*(a 2-a 0)*
      (B 0 1*B 1 2*B 2 0-B 0 2*B 2 1*B 1 0) := by
  simp [chi,trace,diag,pow_two,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply]
  ring

private def ratio (z : ℂ) := if z=0 then 1 else conj z/z

private theorem ratio_unit (z : ℂ) : conj (ratio z)*ratio z=1 := by
  by_cases h : z=0
  · simp [ratio,h]
  · simp [ratio,h]

private theorem ratio_edge (z : ℂ) : ratio z*z=conj z := by
  by_cases h : z=0 <;> simp [ratio,h]

private theorem phases (x y z : ℂ) (hc : x*y*z=conj x*conj y*conj z) :
    ∃ a b c : ℂ, conj a*a=1 ∧ conj b*b=1 ∧ conj c*c=1 ∧
      a*x=conj x*b ∧ b*y=conj y*c ∧ c*z=conj z*a := by
  have unit (p q : ℂ) : conj (ratio p*ratio q)*(ratio p*ratio q)=1 := by
    simp only [map_mul,mul_mul_mul_comm _ _ (ratio p),ratio_unit,one_mul]
  by_cases hx : x=0
  · refine ⟨1,ratio y*ratio z,ratio z,by simp,unit _ _,ratio_unit _,by simp [hx],?_,by simp [ratio_edge]⟩
    rw [mul_right_comm,ratio_edge]
  by_cases hy : y=0
  · refine ⟨ratio x,1,ratio z*ratio x,ratio_unit _,by simp,unit _ _,by simp [ratio_edge],by simp [hy],?_⟩
    rw [mul_right_comm,ratio_edge]
  refine ⟨ratio x*ratio y,ratio y,1,unit _ _,ratio_unit _,by simp,?_,by simp [ratio_edge],?_⟩
  · rw [mul_right_comm,ratio_edge]
  · simp only [one_mul,ratio,if_neg hx,if_neg hy]
    field_simp
    linear_combination hc

theorem cycle_suffices (a : Fin 3 → ℂ) (B : M) (hb : B.IsHermitian)
    (hc : B 0 1*B 1 2*B 2 0=B 0 2*B 2 1*B 1 0) : JointUET (diagonal a) B := by
  have flip (i j : Fin 3) : conj (B i j)=B j i := hb.apply j i
  obtain ⟨u,v,w,hu,hv,hw,e,f,g⟩ := phases (B 0 1) (B 1 2) (B 2 0) (by simpa only [flip,mul_comm,mul_left_comm,mul_assoc] using hc)
  let t : Fin 3 → ℂ := ![u,v,w]
  have ht (i) : conj (t i)*t i=1 := by fin_cases i <;> assumption
  let D := diagonal t
  have dd : Dᴴ*D=1 := by
    rw [show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,
        diagonal_mul_diagonal]; ext i j; simp [diagonal_apply,ht,Matrix.one_apply]
  have dd' : D*Dᴴ=1 := mul_eq_one_comm.mp dd
  refine ⟨⟨D,dd,dd'⟩,?_,?_⟩
  · change D*diagonal a*Dᴴ=(diagonal a)ᵀ
    rw [diagonal_transpose,show D*diagonal a=diagonal a*D by simp [D,diagonal_mul_diagonal,mul_comm],Matrix.mul_assoc,dd',mul_one]
  · change D*B*Dᴴ=Bᵀ
    suffices h : D*B=Bᵀ*D by rw [h,Matrix.mul_assoc,dd',mul_one]
    have rev (p q s : ℂ) (hp : conj p*p=1) (hq : conj q*q=1)
        (h : p*s=conj s*q) : q*conj s=s*p := by
      have h' := congrArg (fun a : ℂ => conj a) h
      simp only [map_mul,Complex.conj_conj] at h'
      linear_combination q*p*h' - q*conj s*hp + s*p*hq
    have e' := rev _ _ _ hu hv e
    have f' := rev _ _ _ hv hw f
    have g' := rev _ _ _ hw hu g
    simp only [flip] at e f g e' f' g'
    ext i j
    simp only [D,diagonal_mul,mul_diagonal,transpose_apply]
    fin_cases i <;> fin_cases j <;> first | assumption | exact mul_comm _ _

theorem diagonal_criterion (a : Fin 3 → ℂ) (B : M) (hb : B.IsHermitian)
    (ha : Function.Injective a) : JointUET (diagonal a) B ↔ chi (diagonal a) B=0 := by
  refine ⟨necessary _ _,fun h => cycle_suffices a B hb ?_⟩
  rw [diagonal_invariant,mul_eq_zero] at h
  have ne (i j : Fin 3) (hij : i≠j) : a i-a j≠0 := sub_ne_zero.mpr (ha.ne hij)
  exact sub_eq_zero.mp (h.resolve_left (mul_ne_zero (mul_ne_zero (ne _ _ (by decide)) (ne _ _ (by decide))) (ne _ _ (by decide))))

private abbrev act (U : unitaryGroup (Fin 3) ℂ) := Unitary.conjStarAlgAut ℂ M U

private theorem change_basis {A B : M} (U : unitaryGroup (Fin 3) ℂ) (h : JointUET A B) :
    JointUET (act U A) (act U B) := by
  obtain ⟨S,ha,hb⟩ := h
  let C := UnitaryGroup.map_star U
  refine ⟨C*S*U⁻¹,?_,?_⟩ <;>
    (apply (show ∀ X : M, act S X=Xᵀ → act (C*S*U⁻¹) (act U X)=(act U X)ᵀ from by
      intro X hx
      rw [← Unitary.conjStarAlgAut_mul_apply]
      simp only [inv_mul_cancel_right,Unitary.conjStarAlgAut_mul_apply,hx]
      change (U:M).map star * Xᵀ * ((U:M).map star)ᴴ = ((U:M)*X*(U:M)ᴴ)ᵀ
      rw [transpose_mul,transpose_mul,conjTranspose_transpose,Matrix.mul_assoc]
      congr 2
      ext i j; simp); assumption)

theorem simple_spectrum {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : Function.Injective ha.eigenvalues) : JointUET A B ↔ chi A B=0 := by
  refine ⟨necessary _ _,fun h => ?_⟩
  let U := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ)
  let C := act U⁻¹ B
  have ad : act U D=A := ha.spectral_theorem.symm
  have bc : act U C=B := by
    unfold C act; rw [← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel]; simp
  have cz : chi D C=0 := by
    rw [← ad,← bc,chi_words] at h
    change word ((U:M)*D*(U:M)ᴴ) ((U:M)*C*(U:M)ᴴ) - word ((U:M)*C*(U:M)ᴴ) ((U:M)*D*(U:M)ᴴ)=0 at h
    rw [word_conj,word_conj] at h
    rwa [chi_words]
  have ch : C.IsHermitian := by
    change (act U⁻¹ B)ᴴ=act U⁻¹ B
    change star (act U⁻¹ B)=_
    rw [← map_star,show star B=B from hb.eq]
  have inj : Function.Injective (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ) :=
    Complex.ofReal_injective.comp hs
  rw [← ad,← bc]
  exact change_basis U ((diagonal_criterion _ C ch inj).2 cz)

private theorem two_values (f : Fin 3 → ℝ) (h : ¬Function.Injective f) :
    ∃ x y, ∀ i, f i=x ∨ f i=y := by
  by_cases e : f 0=f 1
  · exact ⟨f 0,f 2,fun i => by fin_cases i <;> simp_all⟩
  by_cases g : f 0=f 2
  · exact ⟨f 0,f 1,fun i => by fin_cases i <;> simp_all⟩
  by_cases j : f 1=f 2
  · exact ⟨f 0,f 1,fun i => by fin_cases i <;> simp_all⟩
  exact False.elim (h (by intro i j' eq; fin_cases i <;> fin_cases j' <;> simp_all))

private theorem quadratic {C : M} (hc : C.IsHermitian) (hs : ¬Function.Injective hc.eigenvalues) :
    ∃ s p : ℂ, C*C=s • C - p • (1:M) := by
  obtain ⟨x,y,hxy⟩ := two_values _ hs
  let f := (RCLike.ofReal ∘ hc.eigenvalues : Fin 3 → ℂ)
  let D := diagonal f
  let F := act hc.eigenvectorUnitary
  have eq : F D=C := hc.spectral_theorem.symm
  refine ⟨(x:ℂ)+y,(x:ℂ)*y,?_⟩
  have id : D*D=((x:ℂ)+y) • D-((x:ℂ)*y) • (1:M) := by
    rw [show D*D=diagonal (fun i => f i*f i) from diagonal_mul_diagonal _ _]
    ext i j
    by_cases hij : i=j
    · subst j; simp [D,f]
      rcases hxy i with h | h <;> rw [h] <;> ring
    · simp [D,hij]
  simpa only [map_mul,map_sub,map_smul,map_one,eq] using congrArg F id

private theorem degenerate_cycle {C : M} (hc : C.IsHermitian) (hs : ¬Function.Injective hc.eigenvalues) :
    C 0 1*C 1 2*C 2 0=C 0 2*C 2 1*C 1 0 := by
  obtain ⟨s,p,h⟩ := quadratic hc hs
  have e := congrArg (fun X : M => X 0 1) h
  have g := congrArg (fun X : M => X 1 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_succ] at e g
  linear_combination C 0 1*g - C 1 0*e

theorem joint_iff {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    JointUET A B ↔ chi A B=0 := by
  refine ⟨necessary _ _,fun h => ?_⟩
  let U := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ)
  let C := act U⁻¹ B
  have ad : act U D=A := ha.spectral_theorem.symm
  have bc : act U C=B := by
    unfold C act; rw [← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel]; simp
  have ch : C.IsHermitian := by
    change star (act U⁻¹ B)=_
    rw [← map_star,show star B=B from hb.eq]
  rw [← ad,← bc]
  apply change_basis U
  by_cases hs : Function.Injective ch.eigenvalues
  · have dh : D.IsHermitian := isHermitian_diagonal_iff.mpr (fun i => by change conj (ha.eigenvalues i : ℂ) = _; simp)
    have cz : chi C D=0 := by
      rw [← ad,← bc,chi_words] at h
      change word ((U:M)*D*(U:M)ᴴ) ((U:M)*C*(U:M)ᴴ) - word ((U:M)*C*(U:M)ᴴ) ((U:M)*D*(U:M)ᴴ)=0 at h
      rw [word_conj,word_conj] at h
      exact (chi_words _ _).trans (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    obtain ⟨S,hc,hd⟩ := (simple_spectrum ch dh hs).2 cz
    exact ⟨S,hd,hc⟩
  · exact cycle_suffices _ C ch (degenerate_cycle ch hs)

private theorem cancellation {A B : M} (h : JointUET A B)
    (hw : ∃ W : unitaryGroup (Fin 3) ℂ, ∀ X ∈ ({A,B} : Set M),
      X+(W:M)*X*(W:M)ᴴ+(W:M)ᴴ*X*(W:M)=0) : TransposeCancellation A B := by
  obtain ⟨S,ha,hb⟩ := h
  obtain ⟨W,hw⟩ := hw
  refine ⟨S*W,S*W⁻¹,fun X hx => ?_⟩
  have hX : act S X=Xᵀ := by rcases hx with he | he <;> first | exact he ▸ ha | exact he ▸ hb
  have z : X+act W X+act W⁻¹ X=0 := by
    change X+(W:M)*X*(W:M)ᴴ+(W:M)ᴴ*X*((W:M)ᴴ)ᴴ=0
    rw [conjTranspose_conjTranspose]; exact hw X hx
  have a := congrArg (act S) z
  change Xᵀ+act (S*W) X+act (S*W⁻¹) X=0
  simpa only [map_add,map_zero,← Unitary.conjStarAlgAut_mul_apply,hX] using a

end QutritCriterion
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/- This premise is the exact public signature of P60.joint_cancellation. -/
variable (joint_cancellation : ∀ (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0),
    ∃ W : Matrix.unitaryGroup (Fin 3) ℂ, ∀ M ∈ ({A, B} : Set (Mat (Fin 3))),
      M + (W : Mat (Fin 3)) * M * (W : Mat (Fin 3))ᴴ + (W : Mat (Fin 3))ᴴ * M * (W : Mat (Fin 3)) = 0)

include joint_cancellation in
theorem transpose_criterion_of_joint_cancellation (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0) :
    (JointUET A B ↔ chi A B = 0) ∧ (chi A B = 0 → TransposeCancellation A B) := by
  exact ⟨QutritCriterion.joint_iff hA hB, fun h => QutritCriterion.cancellation ((QutritCriterion.joint_iff hA hB).2 h) (joint_cancellation A B hA hB htA htB)⟩

end QAlgorithms.Papers.Independent.Information100.P60

end

#print axioms QutritCriterion.joint_iff
#print axioms QAlgorithms.Papers.Independent.Information100.P60.transpose_criterion_of_joint_cancellation

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF pp.21–22, Theorem 4, including the Eq.(67) consequence. -/
theorem transpose_criterion (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0) :
    (JointUET A B ↔ chi A B = 0) ∧ (chi A B = 0 → TransposeCancellation A B) := transpose_criterion_of_joint_cancellation JointHollow.joint_cancellation A B hA hB htA htB

end QAlgorithms.Papers.Independent.Information100.P60

end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ComplexConjugate
namespace ProbePair
local notation "M" => Mat (Fin 3)
private abbrev act := Unitary.conjStarAlgAut ℂ M
private theorem tr_conj (U : unitaryGroup (Fin 3) ℂ) (X : M) : (act U X).trace=X.trace := by
  change ((U:M)*X*(U:M)ᴴ).trace=_; rw [trace_mul_cycle,show (U:M)ᴴ*(U:M)=1 from Unitary.coe_star_mul_self _,one_mul]
private theorem det_conj (U : unitaryGroup (Fin 3) ℂ) (X : M) : (act U X).det=X.det := by
  change ((U:M)*X*(U:M)ᴴ).det=_
  rw [det_mul,det_mul,mul_right_comm,← det_mul,show (U:M)*(U:M)ᴴ=1 from Unitary.coe_mul_star_self _,det_one,one_mul]

theorem invariant_det (A B : M) (ha : A.IsHermitian) : chi A B=(A*B-B*A).det := by
  let U := ha.eigenvectorUnitary
  let a := (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ)
  let D := diagonal a
  let C := act U⁻¹ B
  have ad : act U D=A := ha.spectral_theorem.symm
  have bc : act U C=B := by unfold C act; rw [← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel]; simp
  rw [← ad,← bc,chi]
  simp only [← map_pow (act U)]
  simp only [← map_mul (act U),← map_sub (act U),tr_conj,det_conj]
  change chi (diagonal a) C=_
  rw [QutritCriterion.diagonal_invariant,Matrix.det_fin_three]
  simp only [D,Matrix.sub_apply,diagonal_mul,mul_diagonal]; ring

private theorem low (A B : M) (h : A.rank≤1) : (A*B-B*A).det=0 := by
  by_contra hn
  have r := Matrix.rank_of_det_ne_zero hn
  have l := Matrix.rank_mul_le_left A B
  have s := Matrix.rank_mul_le_right B A
  have sub : LinearMap.range (A*B-B*A).mulVecLin ≤
      LinearMap.range (A*B).mulVecLin ⊔ LinearMap.range (B*A).mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change (A*B-B*A) *ᵥ v ∈ _
    rw [sub_mulVec]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨v,rfl⟩) (Submodule.mem_sup_right ⟨v,rfl⟩)
  have t := (Submodule.finrank_mono sub).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  change (A*B-B*A).rank ≤ (A*B).rank + (B*A).rank at t
  simp at r; omega

private theorem repeated (A B : M) (h : RepeatedEigenvalue A) : (A*B-B*A).det=0 := by
  obtain ⟨x,hx⟩ := h
  let C := A-x • 1
  have e := C.mulVecLin.finrank_range_add_finrank_ker
  have hC : C.rank≤1 := by
    change C.rank+Module.finrank ℂ (LinearMap.ker C.mulVecLin)=_ at e
    simp at e; change 2 ≤ Module.finrank ℂ (LinearMap.ker C.mulVecLin) at hx; omega
  simpa only [C,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,sub_sub_sub_cancel_right] using low C B hC

theorem special_invariant {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) (h : SpecialPair A B) :
    chi A B=0 := by
  have pure_rank (X : M) (hp : Pure X) : X.rank≤1 := by
    obtain ⟨v,_,rfl⟩ := hp
    exact Matrix.rank_vecMulVec_le (v : Fin 3 → ℂ) (fun j => conj (v j))
  have flip : (A*B-B*A).det=0 ↔ (B*A-A*B).det=0 := by
    rw [← neg_sub (A*B) (B*A),det_neg]; norm_num
  rw [invariant_det _ _ ha]
  rcases h with ⟨ar,br⟩|eq|⟨v,hv,x,y,ax,by'⟩|ra|rb|pa|pb
  · apply (invariant_det _ _ ha) ▸ QutritCriterion.necessary _ _
    refine ⟨1,?_,?_⟩ <;> change (1:M)*_*1ᴴ=_ <;> rw [conjTranspose_one,one_mul,mul_one]
    · ext i j; exact (ha.apply i j).symm.trans (Complex.conj_eq_iff_im.mpr (ar j i))
    · ext i j; exact (hb.apply i j).symm.trans (Complex.conj_eq_iff_im.mpr (br j i))
  · simp [eq]
  · by_contra hn; apply hv
    apply Matrix.mulVec_injective_of_det_ne_zero hn
    rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,ax,by',mulVec_smul,mulVec_smul,ax,by',smul_comm,sub_self,mulVec_zero]
  · exact repeated _ _ ra
  · exact flip.mpr (repeated _ _ rb)
  · exact low _ _ (pure_rank _ pa)
  · exact flip.mpr (low _ _ (pure_rank _ pb))

private def center (X : M) := X-(1/3:ℂ) • 1
private theorem centered (X : M) (h : IsDensityMatrix X) :
    (center X).IsHermitian ∧ (center X).trace=0 := by
  constructor
  · change (X-(1/3:ℂ) • 1)ᴴ=_
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,h.1.1.eq]; norm_num [center]
  · simp [center,trace_sub,trace_smul,h.2]
theorem simulate {A B : M} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) (h : chi A B=0) :
    ∃ U V : unitaryGroup (Fin 3) ℂ, ∀ X ∈ ({A,B} : Set M),
    (1/2:ℂ) • ((U:M)*X*(U:M)ᴴ+(V:M)*X*(V:M)ᴴ)=wernerHolevo 3 X := by
  obtain ⟨ah,at'⟩ := centered A ha
  obtain ⟨bh,bt⟩ := centered B hb
  have e : center A*center B-center B*center A=A*B-B*A := by
    simp only [center,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_sub,one_mul,mul_one]
    abel
  have cz : chi (center A) (center B)=0 := by rw [invariant_det _ _ ah,e,← invariant_det _ _ ha.1.1,h]
  obtain ⟨U,V,uv⟩ := (transpose_criterion _ _ ah bh at' bt).2 cz
  refine ⟨U,V,fun X hx => ?_⟩
  have mem : center X ∈ ({center A,center B} : Set M) := by rcases hx with h | h <;> subst X <;> simp
  have tr : X.trace=1 := by rcases hx with h | h <;> subst X <;> first | exact ha.2 | exact hb.2
  have eq := uv _ mem
  have shift (T : unitaryGroup (Fin 3) ℂ) : (T:M)*center X*(T:M)ᴴ=(T:M)*X*(T:M)ᴴ-(1/3:ℂ) • 1 := by
    simp only [center,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,show (T:M)*(T:M)ᴴ=1 from Unitary.coe_mul_star_self _]
  rw [shift,shift,center,transpose_sub,transpose_smul,transpose_one] at eq
  unfold wernerHolevo; rw [tr,one_smul]
  ext i j
  have ev := congrArg (fun Z : M => Z i j) eq
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul] at ev ⊢
  linear_combination (1/2:ℂ)*ev

end ProbePair
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal
namespace FixedProbeTest
theorem testing_bound {I} [Fintype I] [DecidableEq I] {R : Set (Mat I)} {s : Mat I} (mem : s ∈ R)
    (ht : s.trace=1) {eps : ℝ} (he : eps<1) : testingBits R s eps ≤ ENNReal.ofReal (-Real.logb 2 (1-eps)) := by
  apply iSup_le; intro T
  have a := T.2.2 s mem
  simp only [effectProb,Matrix.sub_mul,one_mul,trace_sub,Complex.sub_re,ht,Complex.one_re] at a
  have l : 1-eps ≤ effectProb T.1 s := by unfold effectProb; linarith
  rw [if_neg (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr he) l))]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (sub_pos.mpr he) l))

theorem fixed_zero {a b} {R : Set (Maps a b)} {N : Maps a b} (X : Mat (Reg 1 a 2))
    (ht : (output 1 2 N X).trace=1) (matchOutput : ∃ P ∈ R, output 1 2 P X=output 1 2 N X) :
    HasSteinValue (blockRate 1 R N 2 {X}) 0 ∧ fixedExponent 1 R N 2 X=0 := by
  obtain ⟨P,hp,eq⟩ := matchOutput
  have zero_eps (eps : ℝ) (he : eps<1) : Tendsto (fun m => blockRate 1 R N 2 {X} m eps) atTop (𝓝 0) := by
    let c := ENNReal.ofReal (-Real.logb 2 (1-eps))
    have up (m : ℕ) : blockRate 1 R N 2 {X} m eps ≤ c * ((m+1 : ℕ):ℝ≥0∞)⁻¹ := by
      unfold blockRate
      calc
        _ ≤ c / ((2*(m+1) : ℕ):ℝ≥0∞) := by
          gcongr
          apply iSup_le; rintro ⟨Y,hY⟩
          change Y=X at hY; subst Y
          apply testing_bound (eps:=eps) _ _ he
          · exact ⟨P,hp,by rw [eq]⟩
          · change (∑ v : Fin (m+1) → _,∏ i,output 1 2 N X (v i) (v i))=1
            rw [← Fintype.prod_sum (fun (_ : Fin (m+1)) (j : Reg 1 b 2) => output 1 2 N X j j)]; simp only [show ∑ j,output 1 2 N X j j=1 from ht,Finset.prod_const_one]
        _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact_mod_cast (show m+1≤2*(m+1) by omega)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le) up
    simpa using (ENNReal.Tendsto.const_mul (a:=c) (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr ENNReal.ofReal_ne_top))
  letI : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0:ℝ)<1)]; infer_instance
  have he : ∀ᶠ eps in nhdsWithin (0:ℝ) (Set.Ioo 0 1), eps < 1 := eventually_nhdsWithin_of_forall (fun _ h => h.2)
  have lo : Tendsto (fun eps => liminf (fun m => blockRate 1 R N 2 {X} m eps) atTop)
      (nhdsWithin 0 (Set.Ioo 0 1)) (𝓝 0) := tendsto_const_nhds.congr' (he.mono fun eps h => (zero_eps eps h).liminf_eq.symm)
  exact ⟨⟨lo,tendsto_const_nhds.congr' (he.mono fun eps h => (zero_eps eps h).limsup_eq.symm)⟩,lo.liminf_eq⟩

set_option maxHeartbeats 1000000 in
theorem product_output {a b k : ℕ} (P : Maps a b) (tau : Fin k → Mat (Fin a)) :
    output 1 k P (plainProduct tau)=plainProduct (fun i => P (tau i)) := by
  have expand (X : Mat (Fin a)) (y z : Fin b) :
      (∑ i,∑ j, X i j * P (Matrix.single i j 1) y z)=P X y z := by
    have h : X = ∑ i,∑ j, X i j • Matrix.single i j (1:ℂ) := by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
    conv_rhs => rw [h]
    simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]
  apply Matrix.ext; intro y z
  change (∑ x : Fin k → Fin a, ∑ w : Fin k → Fin a,
    (∏ i,tau i (x i) (w i)) * ∏ i,P (Matrix.single (x i) (w i) 1) (y.2 i) (z.2 i))=_
  let f (i : Fin k) (u v : Fin a) := tau i u v * P (Matrix.single u v 1) (y.2 i) (z.2 i)

  have inner (x : Fin k → Fin a) := Fintype.prod_sum (fun i v => f i (x i) v)
  calc
    _ = ∑ x : Fin k → Fin a, ∑ w : Fin k → Fin a, ∏ i, f i (x i) (w i) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm
    _ = ∑ x : Fin k → Fin a, ∏ i, ∑ v, f i (x i) v := Finset.sum_congr rfl fun x _ => (inner x).symm
    _ = ∏ i, ∑ u, ∑ v, f i u v := (Fintype.prod_sum (fun i u => ∑ v, f i u v)).symm
    _ = _ := by
      exact Finset.prod_congr rfl (fun i _ => expand _ _ _)

theorem product_zero {a b : ℕ} {R : Set (Maps a b)} {N : Maps a b} (tau : Fin 2 → Mat (Fin a))
    (ht : ∀ i, (N (tau i)).trace=1) (h : ∃ P ∈ R, ∀ i, P (tau i)=N (tau i)) :
    HasSteinValue (blockRate 1 R N 2 {plainProduct tau}) 0 ∧ fixedExponent 1 R N 2 (plainProduct tau)=0 := by
  apply fixed_zero
  · rw [product_output]
    change (∑ v : (Fin 2 → Fin 1) × (Fin 2 → Fin b), ∏ i, N (tau i) (v.2 i) (v.2 i))=1
    rw [Fintype.sum_prod_type]; simp only [Finset.sum_const,Fintype.card_unique,Finset.card_univ,one_nsmul]
    rw [← Fintype.prod_sum (fun i z => N (tau i) z z)]
    simp only [show ∀ i, ∑ z, N (tau i) z z=1 from ht,Finset.prod_const_one]
  · obtain ⟨P,hp,e⟩ := h
    exact ⟨P,hp,by simp only [product_output,e]⟩

end FixedProbeTest
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal
namespace ProbePair
local notation "M" => Mat (Fin 3)
local notation "U" => unitaryGroup (Fin 3) ℂ
def conjMap (T : U) : Maps 3 3 :=
  (Unitary.conjStarAlgAut ℂ M T).toAlgEquiv.toLinearMap.toContinuousLinearMap

theorem conj_apply (T : U) (X : M) : conjMap T X=(T:M)*X*(T:M)ᴴ := rfl

theorem family_mem {q} (w : Fin q → ℝ) (u : Fin q → U) (hw : ∀ j, 0≤w j) (hs : ∑ j,w j=1) :
    (∑ j, w j • conjMap (u j)) ∈ MU 3 := by
  let E (j) := (Real.sqrt (w j) : ℂ) • (u j : M)
  have sq j : (Real.sqrt (w j) : ℂ)*(Real.sqrt (w j) : ℂ)=w j := by exact_mod_cast Real.mul_self_sqrt (hw j)
  have hE j : (E j)ᴴ*E j=(w j : ℂ) • (1:M) := by
    simp only [E,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,
      show (u j:M)ᴴ*(u j:M)=1 from Unitary.coe_star_mul_self _]
  have apply_eq (X : M) : (∑ j,w j • conjMap (u j)) X=∑ j,(w j:ℂ) • ((u j:M)*X*(u j:M)ᴴ) := by
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,conj_apply]; ext i j; simp [Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul]
  refine ⟨⟨q,E,?_,?_⟩,q,w,u,hw,hs,apply_eq⟩
  · change ∑ j,(E j)ᴴ*E j=1
    simp only [hE,← Finset.sum_smul,← Complex.ofReal_sum,hs,Complex.ofReal_one,one_smul]
  · intro X; rw [apply_eq]
    unfold krausApply
    apply Finset.sum_congr rfl; intro j _
    simp only [E,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

end ProbePair
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix
namespace CovariantQutrit
local notation "M" => Mat (Fin 3)
def coeff (N : Maps 3 3) (i j k l : Fin 3) := N (Matrix.single i j 1) k l

theorem expand (N : Maps 3 3) (X : M) (i j : Fin 3) :
    N X i j=∑ u,∑ v,X u v * coeff N u v i j := by
  have eq : X=∑ u,∑ v,X u v • Matrix.single u v (1:ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
  conv_lhs => rw [eq]
  simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,coeff]

private theorem intertwine (N : Maps 3 3) (h : OrthogonalCovariant N)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hl : Oᵀ*O=1) (hr : O*Oᵀ=1) (i j k l : Fin 3) :
    (∑ u,∑ v,(O u i:ℂ)*O v j*coeff N u v k l)=∑ u,∑ v,(O k u:ℂ)*O l v*coeff N i j u v := by
  let C := O.map (fun x => (x:ℂ))
  have e := congrArg (fun X : M => X k l) (h O hl hr (Matrix.single i j 1))
  change N (C*Matrix.single i j 1*Cᵀ) k l=(C*N (Matrix.single i j 1)*Cᵀ) k l at e
  rw [expand] at e
  have entry (u v : Fin 3) : (C*(Matrix.single i j (1:ℂ):M)*Cᵀ) u v=C u i*C v j := by
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · simp [transpose_apply]
    · intro b _ hbj; rw [mul_single_apply_of_ne (1:ℂ) i j u b hbj C,zero_mul]
    · simp
  simp only [entry,Matrix.mul_apply,transpose_apply,Finset.sum_mul,C,map_apply,coeff] at e ⊢
  rw [Finset.sum_comm (f:=fun v u => ((O k u:ℂ)*N (Matrix.single i j 1) u v)*O l v)] at e
  simpa only [mul_right_comm] using e

private theorem f01 : (0:Fin 3) ≠ 1 := by decide
private theorem f02 : (0:Fin 3) ≠ 2 := by decide
private theorem f10 : (1:Fin 3) ≠ 0 := by decide
private theorem f12 : (1:Fin 3) ≠ 2 := by decide
private theorem f20 : (2:Fin 3) ≠ 0 := by decide
private theorem f21 : (2:Fin 3) ≠ 1 := by decide
private def o0 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i=0 ∧ j=1 then 1 else if i=1 ∧ j=2 then 1 else if i=2 ∧ j=0 then 1 else 0
private theorem o0l : o0ᵀ*o0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o0,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private theorem o0r : o0*o0ᵀ=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o0,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private def o1 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i=0 ∧ j=1 then 1 else if i=1 ∧ j=0 then 1 else if i=2 ∧ j=2 then 1 else 0
private theorem o1l : o1ᵀ*o1=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o1,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private theorem o1r : o1*o1ᵀ=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o1,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private def o2 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i=0 ∧ j=0 then -1 else if i=1 ∧ j=1 then 1 else if i=2 ∧ j=2 then 1 else 0
private theorem o2l : o2ᵀ*o2=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o2,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private theorem o2r : o2*o2ᵀ=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o2,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private def o3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i=0 ∧ j=0 then (3/5) else if i=0 ∧ j=1 then (-4/5) else if i=1 ∧ j=0 then (4/5) else if i=1 ∧ j=1 then (3/5) else if i=2 ∧ j=2 then 1 else 0
private theorem o3l : o3ᵀ*o3=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o3,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
private theorem o3r : o3*o3ᵀ=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [f01,f02,f10,f12,f20,f21,o3,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;> rfl
set_option maxHeartbeats 4000000 in
theorem coefficients (N : Maps 3 3) (h : OrthogonalCovariant N) (i j k l : Fin 3) : coeff N i j k l=
    (if i=j ∧ k=l then coeff N 0 0 1 1 else 0)+(if i=k ∧ j=l then coeff N 0 1 0 1 else 0)+(if i=l ∧ j=k then coeff N 0 1 1 0 else 0) := by
  have h00000 : -1 * coeff N 0 0 1 1 + coeff N 2 2 0 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00001 : -1 * coeff N 0 0 1 2 + coeff N 2 2 0 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00002 : -1 * coeff N 0 0 1 0 + coeff N 2 2 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00010 : -1 * coeff N 0 0 2 1 + coeff N 2 2 1 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00011 : coeff N 2 2 1 1 + -1 * coeff N 0 0 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00012 : -1 * coeff N 0 0 2 0 + coeff N 2 2 1 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00020 : -1 * coeff N 0 0 0 1 + coeff N 2 2 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00021 : -1 * coeff N 0 0 0 2 + coeff N 2 2 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00022 : -1 * coeff N 0 0 0 0 + coeff N 2 2 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 0 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00100 : -1 * coeff N 0 1 1 1 + coeff N 2 0 0 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00101 : -1 * coeff N 0 1 1 2 + coeff N 2 0 0 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00102 : -1 * coeff N 0 1 1 0 + coeff N 2 0 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00110 : coeff N 2 0 1 0 + -1 * coeff N 0 1 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00111 : coeff N 2 0 1 1 + -1 * coeff N 0 1 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00112 : coeff N 2 0 1 2 + -1 * coeff N 0 1 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00120 : -1 * coeff N 0 1 0 1 + coeff N 2 0 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00121 : -1 * coeff N 0 1 0 2 + coeff N 2 0 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00122 : -1 * coeff N 0 1 0 0 + coeff N 2 0 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 1 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00200 : -1 * coeff N 0 2 1 1 + coeff N 2 1 0 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00201 : -1 * coeff N 0 2 1 2 + coeff N 2 1 0 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00202 : -1 * coeff N 0 2 1 0 + coeff N 2 1 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00210 : coeff N 2 1 1 0 + -1 * coeff N 0 2 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00211 : coeff N 2 1 1 1 + -1 * coeff N 0 2 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00212 : -1 * coeff N 0 2 2 0 + coeff N 2 1 1 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00220 : -1 * coeff N 0 2 0 1 + coeff N 2 1 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00221 : -1 * coeff N 0 2 0 2 + coeff N 2 1 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h00222 : -1 * coeff N 0 2 0 0 + coeff N 2 1 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 0 2 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01000 : coeff N 0 2 0 0 + -1 * coeff N 1 0 1 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01001 : coeff N 0 2 0 1 + -1 * coeff N 1 0 1 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01002 : coeff N 0 2 0 2 + -1 * coeff N 1 0 1 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01010 : coeff N 0 2 1 0 + -1 * coeff N 1 0 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01011 : coeff N 0 2 1 1 + -1 * coeff N 1 0 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01012 : coeff N 0 2 1 2 + -1 * coeff N 1 0 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01020 : -1 * coeff N 1 0 0 1 + coeff N 0 2 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01021 : coeff N 0 2 2 1 + -1 * coeff N 1 0 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01022 : -1 * coeff N 1 0 0 0 + coeff N 0 2 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 0 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01100 : coeff N 0 0 0 0 + -1 * coeff N 1 1 1 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01101 : coeff N 0 0 0 1 + -1 * coeff N 1 1 1 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01102 : coeff N 0 0 0 2 + -1 * coeff N 1 1 1 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01110 : coeff N 0 0 1 0 + -1 * coeff N 1 1 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01111 : coeff N 0 0 1 1 + -1 * coeff N 1 1 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01112 : coeff N 0 0 1 2 + -1 * coeff N 1 1 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01120 : coeff N 0 0 2 0 + -1 * coeff N 1 1 0 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01121 : coeff N 0 0 2 1 + -1 * coeff N 1 1 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01122 : coeff N 0 0 2 2 + -1 * coeff N 1 1 0 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 1 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01200 : coeff N 0 1 0 0 + -1 * coeff N 1 2 1 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01201 : coeff N 0 1 0 1 + -1 * coeff N 1 2 1 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01202 : coeff N 0 1 0 2 + -1 * coeff N 1 2 1 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01210 : coeff N 0 1 1 0 + -1 * coeff N 1 2 2 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01211 : coeff N 0 1 1 1 + -1 * coeff N 1 2 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01212 : coeff N 0 1 1 2 + -1 * coeff N 1 2 2 0=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01220 : coeff N 0 1 2 0 + -1 * coeff N 1 2 0 1=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01221 : coeff N 0 1 2 1 + -1 * coeff N 1 2 0 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h01222 : -1 * coeff N 1 2 0 0 + coeff N 0 1 2 2=0 := by
    have e := intertwine N h o0 o0l o0r 1 2 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o0,Fin.sum_univ_three] at e
    linear_combination e
  have h10000 : coeff N 1 1 0 0 + -1 * coeff N 0 0 1 1=0 := by
    have e := intertwine N h o1 o1l o1r 0 0 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10001 : -1 * coeff N 0 0 1 0 + coeff N 1 1 0 1=0 := by
    have e := intertwine N h o1 o1l o1r 0 0 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10002 : coeff N 1 1 0 2 + -1 * coeff N 0 0 1 2=0 := by
    have e := intertwine N h o1 o1l o1r 0 0 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10010 : -1 * coeff N 0 0 0 1 + coeff N 1 1 1 0=0 := by
    have e := intertwine N h o1 o1l o1r 0 0 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10100 : coeff N 1 0 0 0 + -1 * coeff N 0 1 1 1=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10101 : coeff N 1 0 0 1 + -1 * coeff N 0 1 1 0=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10102 : coeff N 1 0 0 2 + -1 * coeff N 0 1 1 2=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10110 : -1 * coeff N 0 1 0 1 + coeff N 1 0 1 0=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10111 : -1 * coeff N 0 1 0 0 + coeff N 1 0 1 1=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10112 : -1 * coeff N 0 1 0 2 + coeff N 1 0 1 2=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10120 : coeff N 1 0 2 0 + -1 * coeff N 0 1 2 1=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 2 0
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10121 : coeff N 1 0 2 1 + -1 * coeff N 0 1 2 0=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h10122 : coeff N 1 0 2 2 + -1 * coeff N 0 1 2 2=0 := by
    have e := intertwine N h o1 o1l o1r 0 1 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o1,Fin.sum_univ_three] at e
    linear_combination e
  have h20001 : 2 * coeff N 0 0 0 1=0 := by
    have e := intertwine N h o2 o2l o2r 0 0 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20010 : 2 * coeff N 0 0 1 0=0 := by
    have e := intertwine N h o2 o2l o2r 0 0 1 0
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20100 : -2 * coeff N 0 1 0 0=0 := by
    have e := intertwine N h o2 o2l o2r 0 1 0 0
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20111 : -2 * coeff N 0 1 1 1=0 := by
    have e := intertwine N h o2 o2l o2r 0 1 1 1
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20112 : -2 * coeff N 0 1 1 2=0 := by
    have e := intertwine N h o2 o2l o2r 0 1 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20121 : -2 * coeff N 0 1 2 1=0 := by
    have e := intertwine N h o2 o2l o2r 0 1 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h20122 : -2 * coeff N 0 1 2 2=0 := by
    have e := intertwine N h o2 o2l o2r 0 1 2 2
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h21012 : -2 * coeff N 1 0 1 2=0 := by
    have e := intertwine N h o2 o2l o2r 1 0 1 2
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h21021 : -2 * coeff N 1 0 2 1=0 := by
    have e := intertwine N h o2 o2l o2r 1 0 2 1
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h21102 : 2 * coeff N 1 1 0 2=0 := by
    have e := intertwine N h o2 o2l o2r 1 1 0 2
    norm_num [f01,f02,f10,f12,f20,f21,o2,Fin.sum_univ_three] at e
    linear_combination e
  have h30001 : (-12/25) * coeff N 0 0 0 0 + (12/25) * coeff N 0 1 0 1 + (12/25) * coeff N 1 0 0 1 + (16/25) * coeff N 0 0 1 0 + (16/25) * coeff N 1 1 0 1 + (12/25) * coeff N 0 0 1 1=0 := by
    have e := intertwine N h o3 o3l o3r 0 0 0 1
    norm_num [f01,f02,f10,f12,f20,f21,o3,Fin.sum_univ_three] at e
    linear_combination e
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · change coeff N 0 0 0 0=coeff N 0 0 1 1+coeff N 0 1 0 1+coeff N 0 1 1 0
    linear_combination h10101 + (-25/12) * h30001 + (4/3) * h10001 + (4/3) * h20010
  · change coeff N 0 0 0 1=0+0+0
    linear_combination (1/2) * h20001
  · change coeff N 0 0 0 2=0+0+0
    linear_combination (1/2) * h20001 + h10010 + h01102
  · change coeff N 0 0 1 0=0+0+0
    linear_combination (1/2) * h20010
  · change coeff N 0 0 1 1=coeff N 0 0 1 1+0+0
    ring
  · change coeff N 0 0 1 2=0+0+0
    linear_combination -1 * h10002 + (1/2) * h21102
  · change coeff N 0 0 2 0=0+0+0
    linear_combination (1/2) * h20010 + h10001 + h01120
  · change coeff N 0 0 2 1=0+0+0
    linear_combination (1/2) * h21102 + h01121
  · change coeff N 0 0 2 2=coeff N 0 0 1 1+0+0
    linear_combination h10000 + h01122
  · change coeff N 0 1 0 0=0+0+0
    linear_combination (-1/2) * h20100
  · change coeff N 0 1 0 1=0+coeff N 0 1 0 1+0
    ring
  · change coeff N 0 1 0 2=0+0+0
    linear_combination -1 * h10112 + (-1/2) * h21012
  · change coeff N 0 1 1 0=0+0+coeff N 0 1 1 0
    ring
  · change coeff N 0 1 1 1=0+0+0
    linear_combination (-1/2) * h20111
  · change coeff N 0 1 1 2=0+0+0
    linear_combination (-1/2) * h20112
  · change coeff N 0 1 2 0=0+0+0
    linear_combination -1 * h10121 + (-1/2) * h21021
  · change coeff N 0 1 2 1=0+0+0
    linear_combination (-1/2) * h20121
  · change coeff N 0 1 2 2=0+0+0
    linear_combination (-1/2) * h20122
  · change coeff N 0 2 0 0=0+0+0
    linear_combination (-1/2) * h20100 + h10111 + h01000
  · change coeff N 0 2 0 1=0+0+0
    linear_combination (-1/2) * h21012 + h01001
  · change coeff N 0 2 0 2=0+coeff N 0 1 0 1+0
    linear_combination h10110 + h01002
  · change coeff N 0 2 1 0=0+0+0
    linear_combination (-1/2) * h21021 + h01010
  · change coeff N 0 2 1 1=0+0+0
    linear_combination (-1/2) * h20122 + h10122 + h01011
  · change coeff N 0 2 1 2=0+0+0
    linear_combination (-1/2) * h20121 + h10120 + h01012
  · change coeff N 0 2 2 0=0+0+coeff N 0 1 1 0
    linear_combination h10101 + h01020
  · change coeff N 0 2 2 1=0+0+0
    linear_combination (-1/2) * h20112 + h10102 + h01021
  · change coeff N 0 2 2 2=0+0+0
    linear_combination (-1/2) * h20111 + h10100 + h01022
  · change coeff N 1 0 0 0=0+0+0
    linear_combination (-1/2) * h20111 + h10100
  · change coeff N 1 0 0 1=0+0+coeff N 0 1 1 0
    linear_combination h10101
  · change coeff N 1 0 0 2=0+0+0
    linear_combination (-1/2) * h20112 + h10102
  · change coeff N 1 0 1 0=0+coeff N 0 1 0 1+0
    linear_combination h10110
  · change coeff N 1 0 1 1=0+0+0
    linear_combination (-1/2) * h20100 + h10111
  · change coeff N 1 0 1 2=0+0+0
    linear_combination (-1/2) * h21012
  · change coeff N 1 0 2 0=0+0+0
    linear_combination (-1/2) * h20121 + h10120
  · change coeff N 1 0 2 1=0+0+0
    linear_combination (-1/2) * h21021
  · change coeff N 1 0 2 2=0+0+0
    linear_combination (-1/2) * h20122 + h10122
  · change coeff N 1 1 0 0=coeff N 0 0 1 1+0+0
    linear_combination h10000
  · change coeff N 1 1 0 1=0+0+0
    linear_combination (1/2) * h20010 + h10001
  · change coeff N 1 1 0 2=0+0+0
    linear_combination (1/2) * h21102
  · change coeff N 1 1 1 0=0+0+0
    linear_combination (1/2) * h20001 + h10010
  · change coeff N 1 1 1 1=coeff N 0 0 1 1+coeff N 0 1 0 1+coeff N 0 1 1 0
    linear_combination -1 * h01100 + h10101 + (-25/12) * h30001 + (4/3) * h10001 + (4/3) * h20010
  · change coeff N 1 1 1 2=0+0+0
    linear_combination -1 * h01101 + (1/2) * h20001
  · change coeff N 1 1 2 0=0+0+0
    linear_combination -1 * h01112 + -1 * h10002 + (1/2) * h21102
  · change coeff N 1 1 2 1=0+0+0
    linear_combination -1 * h01110 + (1/2) * h20010
  · change coeff N 1 1 2 2=coeff N 0 0 1 1+0+0
    linear_combination -1 * h01111
  · change coeff N 1 2 0 0=0+0+0
    linear_combination -1 * h01222 + (-1/2) * h20122
  · change coeff N 1 2 0 1=0+0+0
    linear_combination -1 * h01220 + -1 * h10121 + (-1/2) * h21021
  · change coeff N 1 2 0 2=0+0+0
    linear_combination -1 * h01221 + (-1/2) * h20121
  · change coeff N 1 2 1 0=0+0+0
    linear_combination -1 * h01202 + -1 * h10112 + (-1/2) * h21012
  · change coeff N 1 2 1 1=0+0+0
    linear_combination -1 * h01200 + (-1/2) * h20100
  · change coeff N 1 2 1 2=0+coeff N 0 1 0 1+0
    linear_combination -1 * h01201
  · change coeff N 1 2 2 0=0+0+0
    linear_combination -1 * h01212 + (-1/2) * h20112
  · change coeff N 1 2 2 1=0+0+coeff N 0 1 1 0
    linear_combination -1 * h01210
  · change coeff N 1 2 2 2=0+0+0
    linear_combination -1 * h01211 + (-1/2) * h20111
  · change coeff N 2 0 0 0=0+0+0
    linear_combination h00100 + (-1/2) * h20111
  · change coeff N 2 0 0 1=0+0+0
    linear_combination h00101 + (-1/2) * h20112
  · change coeff N 2 0 0 2=0+0+coeff N 0 1 1 0
    linear_combination h00102
  · change coeff N 2 0 1 0=0+0+0
    linear_combination h00110 + (-1/2) * h20121
  · change coeff N 2 0 1 1=0+0+0
    linear_combination h00111 + (-1/2) * h20122
  · change coeff N 2 0 1 2=0+0+0
    linear_combination -1 * h10121 + h00112 + (-1/2) * h21021
  · change coeff N 2 0 2 0=0+coeff N 0 1 0 1+0
    linear_combination h00120
  · change coeff N 2 0 2 1=0+0+0
    linear_combination -1 * h10112 + h00121 + (-1/2) * h21012
  · change coeff N 2 0 2 2=0+0+0
    linear_combination h00122 + (-1/2) * h20100
  · change coeff N 2 1 0 0=0+0+0
    linear_combination (-1/2) * h20122 + h10122 + h01011 + h00200
  · change coeff N 2 1 0 1=0+0+0
    linear_combination (-1/2) * h20121 + h10120 + h01012 + h00201
  · change coeff N 2 1 0 2=0+0+0
    linear_combination (-1/2) * h21021 + h01010 + h00202
  · change coeff N 2 1 1 0=0+0+0
    linear_combination (-1/2) * h20112 + h10102 + h01021 + h00210
  · change coeff N 2 1 1 1=0+0+0
    linear_combination (-1/2) * h20111 + h10100 + h01022 + h00211
  · change coeff N 2 1 1 2=0+0+coeff N 0 1 1 0
    linear_combination h10101 + h01020 + h00212
  · change coeff N 2 1 2 0=0+0+0
    linear_combination (-1/2) * h21012 + h01001 + h00220
  · change coeff N 2 1 2 1=0+coeff N 0 1 0 1+0
    linear_combination h10110 + h01002 + h00221
  · change coeff N 2 1 2 2=0+0+0
    linear_combination (-1/2) * h20100 + h10111 + h01000 + h00222
  · change coeff N 2 2 0 0=coeff N 0 0 1 1+0+0
    linear_combination h00000
  · change coeff N 2 2 0 1=0+0+0
    linear_combination -1 * h10002 + h00001 + (1/2) * h21102
  · change coeff N 2 2 0 2=0+0+0
    linear_combination h00002 + (1/2) * h20010
  · change coeff N 2 2 1 0=0+0+0
    linear_combination (1/2) * h21102 + h01121 + h00010
  · change coeff N 2 2 1 1=coeff N 0 0 1 1+0+0
    linear_combination h10000 + h01122 + h00011
  · change coeff N 2 2 1 2=0+0+0
    linear_combination (1/2) * h20010 + h10001 + h01120 + h00012
  · change coeff N 2 2 2 0=0+0+0
    linear_combination h00020 + (1/2) * h20001
  · change coeff N 2 2 2 1=0+0+0
    linear_combination (1/2) * h20001 + h10010 + h01102 + h00021
  · change coeff N 2 2 2 2=coeff N 0 0 1 1+coeff N 0 1 0 1+coeff N 0 1 1 0
    linear_combination h10101 + (-25/12) * h30001 + h00022 + (4/3) * h10001 + (4/3) * h20010
end CovariantQutrit
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CovariantQutrit
local notation "M" => Mat (Fin 3)
theorem form (N : Maps 3 3) (hc : OrthogonalCovariant N) :
    ∃ a b c : ℂ, ∀ X : M, N X = (a*X.trace) • 1+b • X+c • Xᵀ := by
  generalize ea : coeff N 0 0 1 1=a
  generalize eb : coeff N 0 1 0 1=b
  generalize ec : coeff N 0 1 1 0=c
  have e := coefficients N hc
  simp only [ea,eb,ec] at e
  refine ⟨a,b,c,fun X => ?_⟩
  ext k l
  rw [expand]
  simp_rw [e]
  simp only [mul_add,Finset.sum_add_distrib,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply]
  have pick (k l : Fin 3) (u : ℂ) : (∑ i, ∑ j, if i=k ∧ j=l then u*X i j else 0)=u*X k l := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  by_cases e : k=l
  · subst l; simp [trace,diag_apply,Finset.mul_sum,pick,mul_comm,mul_ite,Matrix.one_apply]
  · simp [e,mul_ite,Matrix.one_apply,mul_comm]
    rw [pick k l b,pick l k c]

theorem positive_N (N : Maps 3 3) (hn : IsChannel N) {X : M} (hx : X.PosSemidef) :
    (N X).PosSemidef ∧ (N X).trace=X.trace := by
  obtain ⟨k,E,he,eq⟩ := hn; rw [eq]
  refine ⟨posSemidef_sum _ (fun i _ => hx.mul_mul_conjTranspose_same _),?_⟩
  unfold krausApply; rw [trace_sum]
  simp_rw [trace_mul_cycle (E _) X _]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i,(E i)ᴴ*E i=1 from he,one_mul]

theorem real_form (N : Maps 3 3) (hn : IsChannel N) (hc : OrthogonalCovariant N) :
    ∃ a b c : ℝ, 3*a+b+c=1 ∧ 0≤a ∧ 0≤a+b ∧ 0≤a+c ∧ 0≤a+b+c ∧
    ∀ X : M, N X=((a:ℂ)*X.trace) • 1+(b:ℂ) • X+(c:ℂ) • Xᵀ := by
  obtain ⟨a,b,c,form⟩ := form N hc
  let u : Fin 3 → ℂ := ![1,0,0]
  let v : Fin 3 → ℂ := ![1,Complex.I,0]
  let E := vecMulVec u (star u)
  let V := vecMulVec v (star v)
  obtain ⟨he,te⟩ := positive_N N hn (posSemidef_vecMulVec_self_star u)
  obtain ⟨hv,_⟩ := positive_N N hn (posSemidef_vecMulVec_self_star v)
  change (N E).PosSemidef at he; change (N V).PosSemidef at hv
  have ea : N E 1 1=a := by
    rw [form]; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,trace,diag_apply,E,vecMulVec_apply,Pi.star_apply,Fin.sum_univ_succ]
    norm_num [u,show (![1,0,0] : Fin 3 → ℂ) 2=0 from rfl,Complex.star_def,Matrix.one_apply]
  have eq : N E 0 0=a+b+c := by
    rw [form]; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,trace,diag_apply,E,vecMulVec_apply,Pi.star_apply,Fin.sum_univ_succ]
    norm_num [u,show (![1,0,0] : Fin 3 → ℂ) 2=0 from rfl,Complex.star_def,Matrix.one_apply]
  have nrm : 3*a+b+c=1 := by
    change (N E).trace=E.trace at te; rw [form] at te
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,trace,diag_apply,E,vecMulVec_apply,Pi.star_apply,Fin.sum_univ_succ] at te
    norm_num [u,show (![1,0,0] : Fin 3 → ℂ) 2=0 from rfl,Complex.star_def,Matrix.one_apply] at te
    linear_combination te
  have expect1 : star v ⬝ᵥ (N V *ᵥ v)=4*(a+b) := by
    rw [form]
    simp only [dotProduct,mulVec,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,trace,diag_apply,V,vecMulVec_apply,Pi.star_apply,Fin.sum_univ_succ]
    norm_num [v,Complex.star_def,Matrix.one_apply]; ring_nf; simp [Complex.I_sq] <;> ring
  have expect2 : star (star v) ⬝ᵥ (N V *ᵥ star v)=4*(a+c) := by
    rw [form]
    simp only [dotProduct,mulVec,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,trace,diag_apply,V,vecMulVec_apply,Pi.star_apply,Fin.sum_univ_succ,star_star]
    norm_num [v,Complex.star_def,Matrix.one_apply]; ring_nf; simp [Complex.I_sq] <;> ring
  have p : 0≤a := ea ▸ he.diag_nonneg
  have q : 0≤a+b+c := eq ▸ he.diag_nonneg
  have hr := expect1 ▸ hv.dotProduct_mulVec_nonneg v
  have hs := expect2 ▸ hv.dotProduct_mulVec_nonneg (star v)
  obtain ⟨ap,ai⟩ := Complex.nonneg_iff.mp p
  obtain ⟨qp,_⟩ := Complex.nonneg_iff.mp q
  obtain ⟨rp,ri⟩ := Complex.nonneg_iff.mp hr
  obtain ⟨sp,si⟩ := Complex.nonneg_iff.mp hs
  norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] at qp rp ri sp si
  have ht := congrArg Complex.re nrm
  norm_num [Complex.mul_re,Complex.add_re] at ht
  refine ⟨a.re,b.re,c.re,by linarith,ap,by linarith,by linarith,by linarith,?_⟩
  have ab : (a.re:ℂ)=a := Complex.ext rfl ai
  have bb : (b.re:ℂ)=b := Complex.ext rfl (by simp; linarith)
  have cb : (c.re:ℂ)=c := Complex.ext rfl (by simp; linarith)
  simpa only [ab,bb,cb] using form

end CovariantQutrit
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal
namespace ProbePair
local notation "M" => Mat (Fin 3)
local notation "U" => unitaryGroup (Fin 3) ℂ
local notation "rot" => Unitary.conjStarAlgAut ℂ M
theorem build_simulator (N : Maps 3 3) (a b c : ℝ) (norm : 3*a+b+c=1)
    (pa : 0≤a) (pb : 0≤a+b) (pc : 0≤a+c) (pbc : 0≤a+b+c)
    (form : ∀ X : M, N X=((a:ℂ)*X.trace) • 1+(b:ℂ) • X+(c:ℂ) • Xᵀ)
    {A B : M} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) (h : chi A B=0) :
    ∃ F ∈ MU 3, ∀ X ∈ ({A,B} : Set M), F X=N X := by
  obtain ⟨S,sa,sb⟩ := (QutritCriterion.joint_iff ha.1.1 hb.1.1).2 h
  obtain ⟨J,K,njk⟩ := simulate ha hb h
  let f : Fin 6 → U := ![1,S⁻¹*J,S⁻¹*K,S,J,K]
  let t := max b (-2*b)
  let w : Fin 6 → ℝ := ![(t+2*b)/3,(t-b)/3,(t-b)/3,(1-t+2*c)/3,(1-t-c)/3,(1-t-c)/3]
  have wt : ∀ i, 0≤w i := by
    intro i; fin_cases i <;> simp [w,t,max_def] <;> split_ifs <;> linarith
  have ws : ∑ i,w i=1 := by simp [w,Fin.sum_univ_succ]; ring
  refine ⟨_,family_mem w f wt ws,fun X hx => ?_⟩
  have st : rot S X=Xᵀ := by rcases hx with e|e <;> subst X <;> assumption
  have tr : X.trace=1 := by rcases hx with e|e <;> subst X <;> first | exact ha.2 | exact hb.2
  have eq : rot J X+rot K X=1-Xᵀ := by
    have eq := njk X hx
    unfold wernerHolevo at eq; rw [tr,one_smul] at eq
    have e := congrArg ((2:ℂ) • ·) eq
    norm_num [smul_smul] at e; exact e
  have eJ : rot (S⁻¹*J) X + rot (S⁻¹*K) X=1-X := by
    have e := congrArg (rot S⁻¹) eq
    simp only [map_add,map_sub,map_one,← st,← Unitary.conjStarAlgAut_mul_apply,inv_mul_cancel] at e
    simpa only [map_one,StarAlgEquiv.one_apply] using e
  rw [form,tr,mul_one]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  change ∑ i,w i • rot (f i) X=_
  simp only [Fin.sum_univ_succ,w,f,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ • rot 1 X + (_ • rot (S⁻¹*J) X + (_ • rot (S⁻¹*K) X +
    (_ • rot S X + (_ • rot J X+_ • rot K X))))=_
  rw [show rot 1 X=X by simp,st]
  ext i j
  have e₁ := congrArg (fun Z : M => Z i j) eq
  have e₂ := congrArg (fun Z : M => Z i j) eJ
  have nrm : (3:ℂ)*a+b+c=1 := by exact_mod_cast norm
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat] at e₁ e₂ ⊢
  linear_combination ((t:ℂ)-b)/3*e₂+(1-t-c:ℂ)/3*e₁ - (1:M) i j/3*nrm

end ProbePair
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal
namespace ProbePair
/-- One mixed-unitary channel matches the two probes at every repetition. -/
theorem zero_of_invariant (N : Maps 3 3) (hN : IsChannel N) (hc : OrthogonalCovariant N)
    (rho sigma : Mat (Fin 3)) (hr : IsDensityMatrix rho) (hs : IsDensityMatrix sigma) (h : chi rho sigma=0) :
    HasSteinValue (blockRate 1 (MU 3) N 2 {plainProduct ![rho,sigma]}) 0 ∧
    fixedExponent 1 (MU 3) N 2 (plainProduct ![rho,sigma])=0 := 
by
  obtain ⟨a,b,c,eq,pa,pb,pc,pbc,form⟩ := CovariantQutrit.real_form N hN hc
  obtain ⟨F,hF,matchF⟩ := ProbePair.build_simulator N a b c eq pa pb pc pbc form hr hs
    h
  have traceN (X : Mat (Fin 3)) (hx : IsDensityMatrix X) : (N X).trace=1 :=
    (CovariantQutrit.positive_N N hN hx.1).2.trans hx.2
  apply FixedProbeTest.product_zero
  · intro i; fin_cases i
    · exact traceN _ hr
    · exact traceN _ hs
  · refine ⟨F,hF,fun i => ?_⟩
    fin_cases i
    · exact matchF rho (by simp)
    · exact matchF sigma (by simp)
end ProbePair
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF pp.20,23–24, Proposition 1: fixed specified pair, not an optimized exponent. -/
theorem _root_.solution (N : Maps 3 3) (hN : IsChannel N) (hn : N ∉ MU 3)
    (hc : OrthogonalCovariant N) (rho sigma : Mat (Fin 3))
    (hr : IsDensityMatrix rho) (hs : IsDensityMatrix sigma) (h : SpecialPair rho sigma) :
    HasSteinValue (blockRate 1 (MU 3) N 2 {plainProduct ![rho, sigma]}) 0 ∧
    fixedExponent 1 (MU 3) N 2 (plainProduct ![rho, sigma]) = 0 := ProbePair.zero_of_invariant N hN hc rho sigma hr hs (ProbePair.special_invariant hr.1.1 hs.1.1 h)

end QAlgorithms.Papers.Independent.Information100.P60

end
