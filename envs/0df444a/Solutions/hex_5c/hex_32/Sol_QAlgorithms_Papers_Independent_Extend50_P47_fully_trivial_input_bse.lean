-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.fully_trivial_input_bse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:56.661632+00:00
-- url     : https://prove2.me/submissions/55474077-653b-4a3c-8875-4a2f694fc7f0

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
private theorem trpos {P X : M A} (hp : P.PosSemidef) (hx : X.PosSemidef) : 0 ≤ (P*X).trace.re := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem adj_kraus {k : ℕ} (E : Fin k → Matrix B A ℂ) (Q : M B) :
    hsChannelAdjoint (krausApply E) Q = ∑ l,(E l)ᴴ*Q*E l := by
  have unit (l) (a b : B) (i j : A) : (E l*Matrix.single i j (1:ℂ)*(E l)ᴴ) a b = E l a i * star (E l b j) := by
    simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
  ext i j
  simp only [hsChannelAdjoint,Matrix.of_apply,krausApply,Matrix.sum_apply,unit,map_sum,map_mul,
    Complex.conj_conj,Finset.sum_mul,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  change star (E l a i) * star (star (E l b j)) * Q a b = _
  rw [star_star]; ring

theorem adjoint_pair {N : Superop A B} (hn : IsChannel N) (Q : M B) (X : M A) :
    (hsChannelAdjoint N Q*X).trace = (Q*N X).trace := by
  obtain ⟨k,E,_,he⟩ := hn
  have n : N=krausApply E := funext he
  rw [n,adj_kraus]
  simp only [krausApply,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (E l)ᴴ]
  simp only [Matrix.mul_assoc]

theorem acceptance_mono {N : Superop A B} {P : M A} {Q : M B} (hn : BoseChannel P Q N)
    {X : M A} (hx : X.PosSemidef) : effectProb P X ≤ effectProb Q (N X) := by
  have h := trpos hn.2 hx
  simpa [Matrix.sub_mul,trace_sub,adjoint_pair hn.1,effectProb] using h

variable {G : Type*} [Fintype G] [Group G]
theorem group_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g).val)
    Pᴴ=P ∧ P*P=P := by
  intro P
  let D : ℂ := Fintype.card G
  have nz : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mult (g h) : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
  have inv (g) : (U g).valᴴ=(U g⁻¹).val := by rw [map_inv]; rfl
  have fixed g : (U g).val*P=P := by
    change (U g).val*(D⁻¹ • ∑ h,(U h).val)=_
    rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [mult]
    exact congrArg (D⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  constructor
  · dsimp only [P,symmetryControlAverage]
    rw [conjTranspose_smul,conjTranspose_sum]; simp_rw [inv]
    have eq : (∑ x, (U x⁻¹).val) = ∑ x,(U x).val := Equiv.sum_comp (Equiv.inv G) (fun h => (U h).val)
    rw [eq]; simp
  · change (D⁻¹ • ∑ h,(U h).val)*P=P
    rw [Matrix.smul_mul,Matrix.sum_mul]; simp_rw [fixed]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [D]

theorem support_of_acceptance {P X : M A} (ph : Pᴴ=P) (pp : P*P=P)
    (hx : IsDensityMatrix X) (h : 1 ≤ effectProb P X) : X=P*X*P := by
  let F := 1-P
  have fh : Fᴴ=F := by simp [F,ph]
  have ff : F*F=F := by dsimp [F]; noncomm_ring [pp]
  let C := CFC.sqrt X
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*C=X := CFC.sqrt_mul_sqrt_self _ hx.1.nonneg
  have pos := hx.1.mul_mul_conjTranspose_same F
  have u : (F*X*Fᴴ).trace.re ≤ 0 := by
    rw [trace_mul_cycle,fh,ff]
    simpa [F,Matrix.sub_mul,hx.2,effectProb] using sub_nonpos.mpr h
  have tc := Complex.nonneg_iff.mp pos.trace_nonneg
  have z := pos.trace_eq_zero_iff.mp (Complex.ext (le_antisymm u tc.1) (by simpa using tc.2.symm))
  have zc : F*C=0 := Matrix.self_mul_conjTranspose_eq_zero.mp (by
    simpa only [conjTranspose_mul,ch,Matrix.mul_assoc,← Matrix.mul_assoc C C,cc] using z)
  have fx : F*X=0 := by rw [← cc,← Matrix.mul_assoc,zc,Matrix.zero_mul]
  have px : P*X=X := by simpa [F,Matrix.sub_mul,sub_eq_zero,eq_comm] using fx
  have xp : X*P=X := by simpa only [conjTranspose_mul,hx.1.1.eq,ph] using congrArg Matrix.conjTranspose px
  rw [px,xp]
end SymmetryResource
end
noncomputable section
open QAlgorithms Matrix
open scoped ComplexOrder
namespace SymmetryResource
theorem channel_state {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {N : Superop A B}
    (hN : IsChannel N) {X : Matrix A A ℂ} (hx : IsDensityMatrix X) : IsDensityMatrix (N X) := by
  obtain ⟨k,E,he,h⟩ := hN
  rw [h]
  refine ⟨posSemidef_sum _ (fun i _ => hx.1.mul_mul_conjTranspose_same _),?_⟩
  unfold krausApply
  rw [trace_sum]
  simp_rw [trace_mul_cycle (E _) X _]
  rw [← trace_sum, ← Matrix.sum_mul, show ∑ j, (E j)ᴴ * E j = 1 from he, one_mul,hx.2]

end SymmetryResource
end
open SymmetryResource Matrix

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF pp.36,44–45, Proposition 7.5: preserve Bose extensions via the adjoint
inequality of Definition 7.3. An input Bose state already witnesses feasibility. -/
theorem prepared_extension_preserved [Nonempty S] [Nonempty R] [Nonempty R2] [Nonempty S2] (U : G →* Matrix.unitaryGroup (R × S) ℂ)
    (V : G →* Matrix.unitaryGroup (R2 × S2) ℂ)
    (N : Superop S S2) (hN : BSEChannel (fun g => (U g : Mat (R × S)))
      (fun g => (V g : Mat (R2 × S2))) N)
    (rho : Mat S) (hrho : BSE (fun g => (U g : Mat (R × S))) rho) :
    BSE (fun g => (V g : Mat (R2 × S2))) (N rho) := by
  obtain ⟨hn,L,⟨hl,marg⟩,adj⟩ := hN
  obtain ⟨hy,X,⟨hx,supp⟩,hxy⟩ := hrho
  let P := symmetryControlAverage (fun g => (U g).val)
  let Q := symmetryControlAverage (fun g => (V g).val)
  have pp : P*P=P := (group_projector U).2
  have px : P*X=X := calc
    P*X = P*(P*X*P) := congrArg (P*·) supp
    _ = P*X*P := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
    _ = X := supp.symm
  have ac : effectProb P X = 1 := by simp [effectProb,px,hx.2]
  have grows := acceptance_mono (show BoseChannel P Q L from ⟨hl,adj⟩) hx.1
  have out := channel_state hl hx
  refine ⟨channel_state hn hy,L X,⟨out,?_⟩,(marg X).trans (congrArg N hxy)⟩
  exact support_of_acceptance (group_projector V).1 (group_projector V).2 out (ac ▸ grows)


end QAlgorithms.Papers.Independent.Extend50.P47

end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace StatePreparation
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A trace-and-prepare map on an arbitrary finite input space, including mixed outputs. -/
theorem isChannel (rho : Matrix B B ℂ) (hr : IsDensityMatrix rho) :
    IsChannel (fun X : Matrix A A ℂ => X.trace • rho) := by
  classical
  let C := CFC.sqrt rho
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=rho := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hr.1.nonneg
  have ct : (Cᴴ*C).trace=1 := by rw [trace_mul_comm,cc,hr.2]
  let E (k : A×B) : Matrix B A ℂ := fun i j => if j=k.1 then C i k.2 else 0
  have entry (a : A) (b : B) (i j : A) : ((E (a,b))ᴴ * E (a,b)) i j =
      if i=a ∧ j=a then (Cᴴ*C) b b else 0 := by
    rw [Matrix.mul_apply]
    change (∑ u, star (if i=a then C u b else 0) * (if j=a then C u b else 0)) = _
    by_cases hi : i=a <;> by_cases hj : j=a <;> simp [hi,hj,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have act (X : Matrix A A ℂ) (a : A) (b i j : B) : (E (a,b)*X*(E (a,b))ᴴ) i j =
      X a a * (C i b * star (C j b)) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    simp [E,ite_mul,mul_ite,apply_ite]; ring
  let e := (Fintype.equivFin (A×B)).symm
  refine ⟨_,fun k => E (e k),?_,?_⟩
  · unfold IsKrausFamily
    rw [Equiv.sum_comp e (fun k => (E k)ᴴ * E k)]
    ext i j
    simp only [Matrix.sum_apply,Fintype.sum_prod_type,entry]
    by_cases eq : i=j
    · subst j; simpa [Finset.sum_ite_irrel,Matrix.trace,Matrix.diag] using ct
    · simp [ite_and,Finset.sum_ite_irrel,Matrix.one_apply,eq,Ne.symm eq]
  · intro X; unfold krausApply
    rw [Equiv.sum_comp e (fun k => E k * X * (E k)ᴴ)]
    ext i j
    simp only [Matrix.sum_apply,Fintype.sum_prod_type,act,← Finset.mul_sum,← Finset.sum_mul]
    change X.trace * rho i j = X.trace * (C*Cᴴ) i j
    rw [cc]

theorem marginal {R S : Type*} [Fintype R] [Fintype S] (X : Matrix (R×S) (R×S) ℂ) :
    (traceLeft X).trace=X.trace := by
  change (∑ s,∑ r,X (r,s) (r,s)) = ∑ z,X z z
  rw [Finset.sum_comm,Fintype.sum_prod_type]

theorem marginal_smul {R S : Type*} [Fintype R] (a : ℂ) (X : Matrix (R×S) (R×S) ℂ) :
    traceLeft (a • X)=a • traceLeft X := by
  ext; simp [traceLeft,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
end StatePreparation
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace StatePreparation
variable {G R S T D : Type*} [Fintype G] [Group G] [DecidableEq G]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype D] [DecidableEq D] [Nonempty D]
local notation:max "M" A:arg => Matrix A A ℂ
private theorem marginal_state (X : M (R×S)) (hx : IsDensityMatrix X) : IsDensityMatrix (traceLeft X) := by
  have eq : traceLeft X = ∑ i : R,X.submatrix (Prod.mk i) (Prod.mk i) := by ext; simp [traceLeft,Matrix.sum_apply]
  exact ⟨eq ▸ posSemidef_sum _ (fun i _ => hx.1.submatrix _), (marginal X).trans hx.2⟩

private theorem supported_witness {P : M (R×S)} (ph : Pᴴ=P) (pp : P*P=P) (hn : P≠0) :
    ∃ Y, Extension (Bose P) Y := by
  have hp : P.PosSemidef := by simpa only [ph,pp] using posSemidef_self_mul_conjTranspose P
  have nz := mt hp.trace_eq_zero_iff.mp hn
  have tr := Complex.nonneg_iff.mp hp.trace_nonneg
  have realtr : (P.trace.re : ℂ)=P.trace := Complex.ext rfl tr.2
  let X := P.trace.re⁻¹ • P
  have hx : IsDensityMatrix X := by
    refine ⟨hp.smul (inv_nonneg.mpr tr.1),?_⟩
    simp [X,Matrix.trace_smul,Complex.real_smul,realtr,nz]
  refine ⟨traceLeft X,marginal_state X hx,X,⟨hx,?_⟩,rfl⟩
  simp [X,pp]

private theorem unrestricted_witness (rho : M D) (hr : IsDensityMatrix rho) :
    ∃ W : M (T×D), IsDensityMatrix W ∧ traceLeft W=rho := by
  let C : M T := (Fintype.card T : ℝ)⁻¹ • 1
  have hc : IsDensityMatrix C := by
    refine ⟨Matrix.PosSemidef.one.smul (by positivity : 0 ≤ (Fintype.card T : ℝ)⁻¹),?_⟩
    simp [C,trace_smul,Complex.real_smul]
  refine ⟨Matrix.kronecker C rho,⟨hc.1.kronecker hr.1,by simp [trace_kronecker,hc.2,hr.2]⟩,?_⟩
  have eq : traceLeft (Matrix.kronecker C rho)=C.trace • rho := by
    ext; simp [traceLeft,Matrix.kronecker,Matrix.trace,Finset.sum_mul]
  rw [eq,hc.2,one_smul]

private theorem prepare_adjoint {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (W Q : M J) (hw : IsDensityMatrix W) :
    hsChannelAdjoint (fun X : M I => X.trace • W) Q = (Q*W).trace • 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr; intro X
  rw [SymmetryResource.adjoint_pair (isChannel W hw)]
  simp [Matrix.mul_smul,Matrix.smul_mul,trace_smul,mul_comm]

/-- Exact criterion for a trace-and-prepare channel with fixed, possibly
nontrivial reference systems and honest group representations. -/
theorem prepare_iff (U : G →* Matrix.unitaryGroup (R×S) ℂ) (V : G →* Matrix.unitaryGroup (T×D) ℂ)
    (rho : M D) (hr : IsDensityMatrix rho) :
    BSEChannel (fun g => (U g).val) (fun g => (V g).val) (fun X : M S => X.trace • rho) ↔
      (symmetryControlAverage (fun g => (U g).val) ≠ 0 → BSE (fun g => (V g).val) rho) := by
  let P := symmetryControlAverage (fun g => (U g).val)
  let Q := symmetryControlAverage (fun g => (V g).val)
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  obtain ⟨qh,qq⟩ := SymmetryResource.group_projector V
  constructor
  · intro hn hp
    obtain ⟨Y,hy⟩ := supported_witness ph pp hp
    have h := prepared_extension_preserved U V _ hn Y hy
    simpa only [hy.1.2,one_smul] using h
  · intro cond
    have build (W : M (T×D)) (hw : IsDensityMatrix W) (marg : traceLeft W=rho)
        (ineq : ((Q*W).trace • (1:M (R×S)) - P).PosSemidef) :
        BSEChannel (fun g => (U g).val) (fun g => (V g).val) (fun X : M S => X.trace • rho) := by
      refine ⟨isChannel rho hr,(fun X => X.trace • W),⟨isChannel W hw,?_⟩,?_⟩
      · intro X; change traceLeft (X.trace • W)=(traceLeft X).trace • rho; rw [marginal_smul,marg,marginal]
      · exact (prepare_adjoint (I:=R×S) W Q hw) ▸ ineq
    by_cases hp : P=0
    · obtain ⟨W,hw,hm⟩ := unrestricted_witness (T:=T) rho hr
      apply build W hw hm
      rw [hp,sub_zero]
      have pos := (hw.1.mul_mul_conjTranspose_same Q).trace_nonneg
      have eq : Q*Q=Q := qq
      rw [show Qᴴ=Q from qh,trace_mul_cycle,eq] at pos
      exact Matrix.PosSemidef.one.smul pos
    · obtain ⟨_,W,⟨hw,hs⟩,hm⟩ := cond hp
      apply build W hw hm
      have qw : Q*W=W := calc
        Q*W=Q*(Q*W*Q) := congrArg (Q*·) hs
        _ = Q*W*Q := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Q*Q=Q from qq]
        _ = W := hs.symm
      rw [qw,hw.2,one_smul]
      have pos := posSemidef_conjTranspose_mul_self (1-P)
      rwa [conjTranspose_sub,conjTranspose_one,show Pᴴ=P from ph,
        show (1-P)*(1-P)=1-P by noncomm_ring [show P*P=P from pp]] at pos
end StatePreparation
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace StatePreparation
def signAction (I : Type*) [Fintype I] [DecidableEq I] : ℤˣ →* Matrix.unitaryGroup I ℂ where
  toFun u := ⟨((u:ℤ):ℂ) • 1, by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' u v := by apply Subtype.ext; simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm]
theorem sign_average (I : Type*) [Fintype I] [DecidableEq I] :
    symmetryControlAverage (fun g => ((signAction I) g).val)=0 := by
  have all : (Finset.univ : Finset ℤˣ)={1,-1} := rfl
  simp [symmetryControlAverage,all,signAction,show (1:ℤˣ) ≠ -1 by decide]

/-- A two-dimensional input reference can make the channel constraint vacuous
even for a scalar visible input and output. -/
theorem fixed_reference_obstruction :
    let U := signAction (Bool×Unit)
    let V := signAction (Unit×Unit)
    let rho : Matrix Unit Unit ℂ := 1
    BSEChannel (fun g => (U g).val) (fun g => (V g).val) (densityPreparation rho) ∧
      ¬ BSE (fun g => (V g).val) rho := by
  intro U V rho
  have hr : IsDensityMatrix rho := ⟨Matrix.PosSemidef.one,by simp [rho]⟩
  refine ⟨(prepare_iff U V rho hr).2 (fun h => (h (sign_average _)).elim),?_⟩
  rintro ⟨_,W,⟨hw,supp⟩,_⟩
  rw [show symmetryControlAverage (fun g => (V g).val)=0 from sign_average _] at supp
  simp at supp
  have ht := hw.2; simp [supp] at ht
end StatePreparation
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF p.36, proof-intended Proposition 7.4. Source correction: the entire
input RS has dimension one and the trivial representation, including R. The
literal fixed-reference assertion is separately deferred. -/
theorem _root_.solution [Nonempty R2] [Nonempty S2] (V : G →* Matrix.unitaryGroup (R2 × S2) ℂ)
    (N : Superop Unit S2)
    (hN : BSEChannel (fun _ : G => (1 : Mat (Unit × Unit)))
      (fun g => (V g : Mat (R2 × S2))) N) :
    BSE (fun g => (V g : Mat (R2 × S2))) (N 1) ∧
    (∀ rho : Mat S2, IsDensityMatrix rho →
      (BSEChannel (fun _ : G => (1 : Mat (Unit × Unit)))
        (fun g => (V g : Mat (R2 × S2))) (densityPreparation rho) ↔
        BSE (fun g => (V g : Mat (R2 × S2))) rho)) := by
  let U : G →* Matrix.unitaryGroup (Unit×Unit) ℂ := 1
  have avg : symmetryControlAverage (fun g => (U g).val)=1 := by
    change (Fintype.card G : ℂ)⁻¹ • ∑ _ : G,(1 : Mat (Unit×Unit)) = 1
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp
  have inp : BSE (fun g => (U g).val) (1 : Mat Unit) := by
    have hd : IsDensityMatrix (1:Mat (Unit×Unit)) := ⟨Matrix.PosSemidef.one,by simp⟩
    refine ⟨⟨Matrix.PosSemidef.one,by simp⟩,1,⟨hd,?_⟩,?_⟩
    · rw [avg]; simp
    · ext i j; simp [traceLeft]
  refine ⟨prepared_extension_preserved U V N hN 1 inp,?_⟩
  intro rho hr
  have crit := StatePreparation.prepare_iff U V rho hr
  change BSEChannel (fun g => (U g).val) (fun g => (V g).val) (fun X : Mat Unit => X.trace • rho) ↔ _
  rw [crit,avg]; simp

end QAlgorithms.Papers.Independent.Extend50.P47

end
