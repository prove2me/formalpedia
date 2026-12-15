-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bose_channel_closure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:01.458281+00:00
-- url     : https://prove2.me/submissions/0dbd688f-28a9-4a86-a89e-fa18f00311ba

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

theorem adj_kraus {k : ℕ} (E : Fin k → Matrix B A ℂ) (Q : M B) :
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
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace OperationalChannels
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
local notation:max "M" A:arg => Matrix A A ℂ
theorem characterize {P : M A} {Q : M B} (ph : P.IsHermitian) (qh : Q.IsHermitian)
    {N : Superop A B} (hn : IsChannel N) : BoseChannel P Q N ↔
      ∀ rho, IsDensityMatrix rho → effectProb P rho ≤ effectProb Q (N rho) := by
  refine ⟨fun h _ hr => SymmetryResource.acceptance_mono h hr.1,?_⟩
  intro mono
  let H := hsChannelAdjoint N Q-P
  have hh : H.IsHermitian := by
    apply Matrix.IsHermitian.sub _ ph
    obtain ⟨k,E,_,eq⟩ := hn
    rw [show N=krausApply E from funext eq,SymmetryResource.adj_kraus]
    simp [Matrix.IsHermitian,conjTranspose_sum,conjTranspose_mul,qh.eq,Matrix.mul_assoc]
  have normalized (X : M A) (hx : IsDensityMatrix X) : 0 ≤ (H*X).trace.re := by
    simpa [H,Matrix.sub_mul,trace_sub,SymmetryResource.adjoint_pair hn,effectProb] using sub_nonneg.mpr (mono X hx)
  have positive (X : M A) (hx : X.PosSemidef) : 0 ≤ (H*X).trace.re := by
    by_cases hz : X=0
    · simp [hz]
    have nz := mt hx.trace_eq_zero_iff.mp hz
    have tr := Complex.nonneg_iff.mp hx.trace_nonneg
    have xr : (X.trace.re:ℂ)=X.trace := Complex.ext rfl tr.2
    have rp : 0<X.trace.re := lt_of_le_of_ne tr.1 (by intro e; apply nz; rw [← xr,← e]; simp)
    let Y := X.trace.re⁻¹ • X
    have hy : IsDensityMatrix Y := by
      refine ⟨hx.smul (inv_nonneg.mpr rp.le),?_⟩
      simp [Y,trace_smul,Complex.real_smul,xr,nz]
    have p := normalized Y hy
    have q : 0 ≤ X.trace.re⁻¹ * (H*X).trace.re := by simpa [Y,Matrix.mul_smul,trace_smul,Complex.real_smul] using p
    exact nonneg_of_mul_nonneg_right q (inv_pos.mpr rp)
  refine ⟨hn,Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,?_⟩⟩
  intro x
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(hh.im_star_dotProduct_mulVec_self x).symm⟩
  simpa only [mul_vecMulVec,trace_vecMulVec,dotProduct_comm (H *ᵥ x)] using
    positive _ (posSemidef_vecMulVec_self_star x)

theorem id_channel : IsChannel (fun X : M A => X) := by
  refine ⟨1,fun _ => 1,?_,?_⟩
  · simp [IsKrausFamily]
  · intro X; simp [krausApply]

theorem comp_channel {N : Superop A B} {L : Superop B C} (hn : IsChannel N) (hl : IsChannel L) :
    IsChannel (L ∘ N) := by
  obtain ⟨n,E,he,en⟩ := hn
  obtain ⟨l,F,hf,fl⟩ := hl
  let K (u : Fin n × Fin l) := F u.2 * E u.1
  let e := (Fintype.equivFin (Fin n × Fin l)).symm
  refine ⟨_,fun k => K (e k),?_,?_⟩
  · unfold IsKrausFamily; rw [Equiv.sum_comp e (fun u => (K u)ᴴ*K u),Fintype.sum_prod_type]
    change ∑ i, ∑ j, (F j*E i)ᴴ*(F j*E i) = 1
    have each i j : (F j*E i)ᴴ*(F j*E i)=(E i)ᴴ*((F j)ᴴ*F j)*E i := by simp [conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [each]; simp only [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ j,(F j)ᴴ*F j=1 from hf,Matrix.mul_one]
    exact he
  · intro X
    rw [Function.comp_apply,fl,en]; unfold krausApply
    rw [Equiv.sum_comp e (fun u => K u * X * (K u)ᴴ),Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Matrix.mul_sum,Matrix.sum_mul,K,conjTranspose_mul,Matrix.mul_assoc]
end OperationalChannels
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

/-- PDF pp.33–34, Proposition 7.1: identity, composition, and the preparation
channel/state identification. The trivial input representation is the constant 1. -/
theorem _root_.solution [Nonempty A] [Nonempty B] [Nonempty C] (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ) (W : G →* Matrix.unitaryGroup C ℂ) :
    BoseChannel (symmetryControlAverage (fun g => (U g : Mat A))) (symmetryControlAverage (fun g => (U g : Mat A)))
      (fun X => X) ∧
    (∀ (N : Superop A B) (M : Superop B C),
      BoseChannel (symmetryControlAverage (fun g => (U g : Mat A))) (symmetryControlAverage (fun g => (V g : Mat B))) N →
      BoseChannel (symmetryControlAverage (fun g => (V g : Mat B))) (symmetryControlAverage (fun g => (W g : Mat C))) M →
      BoseChannel (symmetryControlAverage (fun g => (U g : Mat A))) (symmetryControlAverage (fun g => (W g : Mat C))) (M ∘ N)) ∧
    (∀ rho : Mat B, IsDensityMatrix rho →
      (BoseChannel (1 : Mat Unit) (symmetryControlAverage (fun g => (V g : Mat B))) (densityPreparation rho) ↔
        Bose (symmetryControlAverage (fun g => (V g : Mat B))) rho)) := by
  let P := symmetryControlAverage (fun g => (U g : Mat A))
  let Q := symmetryControlAverage (fun g => (V g : Mat B))
  let R := symmetryControlAverage (fun g => (W g : Mat C))
  have ph : P.IsHermitian := (SymmetryResource.group_projector U).1
  have qh : Q.IsHermitian := (SymmetryResource.group_projector V).1
  have rh : R.IsHermitian := (SymmetryResource.group_projector W).1
  have qq : Q*Q=Q := (SymmetryResource.group_projector V).2
  refine ⟨(OperationalChannels.characterize ph ph OperationalChannels.id_channel).2 (fun _ _ => le_rfl),?_,?_⟩
  · intro N M hn hm
    apply (OperationalChannels.characterize ph rh (OperationalChannels.comp_channel hn.1 hm.1)).2
    intro X hx
    exact (SymmetryResource.acceptance_mono hn hx.1).trans
      (SymmetryResource.acceptance_mono hm (SymmetryResource.channel_state hn.1 hx).1)
  · intro rho hr
    have chan : IsChannel (densityPreparation rho) := StatePreparation.isChannel rho hr
    rw [OperationalChannels.characterize (P:= (1:Mat Unit)) Matrix.isHermitian_one qh chan]
    constructor
    · intro h
      have ht := h 1 ⟨Matrix.PosSemidef.one,by simp⟩
      refine ⟨hr,SymmetryResource.support_of_acceptance qh qq hr ?_⟩
      simpa [densityPreparation,effectProb] using ht
    · rintro ⟨_,hs⟩ X hx
      have qx : Q*rho=rho := calc
        Q*rho=Q*(Q*rho*Q) := congrArg (Q*·) hs
        _ = Q*rho*Q := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,qq]
        _ = rho := hs.symm
      change effectProb 1 X ≤ effectProb Q (densityPreparation rho X)
      simp [effectProb,densityPreparation,hx.2,qx,hr.2]

end QAlgorithms.Papers.Independent.Extend50.P47

end
