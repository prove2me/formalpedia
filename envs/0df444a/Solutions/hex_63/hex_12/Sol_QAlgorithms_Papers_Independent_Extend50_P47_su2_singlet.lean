-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.su2_singlet
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:31.745026+00:00
-- url     : https://prove2.me/submissions/d0bd6f1f-a100-440a-8302-06fe5f069c4a

import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47 Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace Singlet
local notation "U2" => Matrix.unitaryGroup Bool ℂ
local notation "SU2" => Matrix.specialUnitaryGroup Bool ℂ
local notation "M" => Matrix Bool Bool ℂ
local notation "D" => Matrix (Bool×Bool) (Bool×Bool) ℂ
attribute [local instance] su2MeasurableSpace su2BorelSpace u2MeasurableSpace u2BorelSpace
def s (p : Bool×Bool) : ℂ := if p.1=p.2 then 0 else if p.1 then -1 else 1
def P : D := fun i j => s i*s j/2
theorem pure : pureDensity booleanSinglet=P := by
  have sq : (Real.sqrt 2 : ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h : (((Real.sqrt 2 : ℂ)⁻¹)^2)=1/2 := by rw [inv_pow,sq]; ring
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [pureDensity,booleanSinglet,P,s,← sq,← pow_two] <;> ring_nf <;> simp [sq,h]
def K (a : M) : D := a.kronecker a
theorem determinant (a : M) : a.det=a false false*a true true-a false true*a true false := by
  rw [← det_submatrix_equiv_self finTwoEquiv a,det_fin_two]; rfl
theorem sign (u : SU2) : P*K u.val=P := by
  have h := (determinant u.val).symm.trans u.property.2
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    simp [P,s,K,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.kronecker] <;>
    try ring <;> first | linear_combination h/2 | linear_combination -h/2
private def g (a : M) := Complex.I • a
private theorem units : ∀ a ∈ [pauliX,pauliY,pauliZ],g a ∈ SU2 := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> apply Matrix.mem_specialUnitaryGroup_iff.mpr <;> constructor
  all_goals first
    | rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]; ext i j; cases i <;> cases j <;> norm_num [g,pauliX,pauliY,pauliZ,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,Matrix.one_apply,Matrix.diagonal_apply,Complex.star_def]
    | rw [determinant]; norm_num [g,pauliX,pauliY,pauliZ,Matrix.diagonal_apply]
private theorem four : (1:D)+K (g pauliX)+K (g pauliY)+K (g pauliZ)=4 • P := by
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [g,K,P,s,pauliX,pauliY,pauliZ,Matrix.kronecker,Matrix.one_apply,Matrix.diagonal_apply]
private theorem compactU : IsCompact (U2 : Set M) := by
  apply (isCompact_closedBall (0:M) 1).of_isClosed_subset (isClosed_unitary (R:=M))
  intro u hu; simpa [Metric.mem_closedBall,CStarRing.norm_of_mem_unitary hu]
private local instance : CompactSpace U2 := isCompact_iff_compactSpace.mp compactU
private local instance : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact ((U2 : Set M) ∩ {u : M | u.det=1})
  exact compactU.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem average (mu : Measure SU2) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu] :
    collectiveSU2Average mu=P := by
  let x : SU2 := ⟨_,units pauliX (by simp)⟩
  let y : SU2 := ⟨_,units pauliY (by simp)⟩
  let z : SU2 := ⟨_,units pauliZ (by simp)⟩
  let f (v : SU2) := K v.val
  have kt : Continuous K := by apply continuous_matrix; intro a b; change Continuous (fun u : M => u a.1 b.1*u a.2 b.2); fun_prop
  have hk : Continuous f := kt.comp continuous_subtype_val
  have int (w : SU2) : Integrable (fun u => f (w*u)) mu :=
    (hk.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m (w u : SU2) : f (w*u)=K w.val*f u := Matrix.mul_kronecker_mul _ _ _ _
  have eq (u : SU2) : f u+f (x*u)+f (y*u)+f (z*u)=4 • P := by
    rw [m,m,m]; change f u+K (g pauliX)*f u+K (g pauliY)*f u+K (g pauliZ)*f u=_
    conv_lhs => lhs; lhs; lhs; rw [← Matrix.one_mul (f u)]
    rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.add_mul,four,Matrix.smul_mul]; exact congrArg (4 • ·) (sign u)
  have h := congrArg (fun F : SU2 → D => ∫ u,F u ∂mu) (funext eq)
  change (∫ u,f u+f (x*u)+f (y*u)+f (z*u) ∂mu)=∫ _ : SU2,4 • P ∂mu at h
  have i := hk.integrable_of_hasCompactSupport (μ:=mu) (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun u => f u+f (x*u)) mu := i.add (int x)
  have i3 : Integrable (fun u => f u+f (x*u)+f (y*u)) mu := i2.add (int y)
  rw [integral_add i3 (int z),integral_add i2 (int y),integral_add i (int x)] at h
  simp only [integral_mul_left_eq_self,integral_const,probReal_univ,one_smul] at h
  change (∫ u,f u ∂mu)=P
  ext a b
  have e := congrFun (congrFun h a) b
  simp only [Matrix.add_apply,Matrix.smul_apply,nsmul_eq_mul] at e
  linear_combination e/4

theorem supported (rho : D) : Bose P rho ↔ rho=P := by
  have tr : P.trace=1 := by norm_num [Matrix.trace,Matrix.diag,P,s,Fintype.sum_prod_type,Fintype.sum_bool]
  have scalar (X : D) : P*X*P=(P*X).trace • P := by
    ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
      simp [P,s,Matrix.mul_apply,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,Fintype.sum_bool] <;> ring
  have pp : P*P=P := by
    ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [P,s,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  constructor
  · rintro ⟨hd,he⟩
    rw [scalar] at he
    have h := congrArg Matrix.trace he
    rw [hd.2,Matrix.trace_smul,tr,smul_eq_mul,mul_one] at h
    simpa only [← h,one_smul] using he
  · rintro rfl
    exact ⟨⟨pure ▸ Matrix.posSemidef_vecMulVec_self_star (booleanSinglet : Bool×Bool → ℂ),tr⟩,by rw [pp,pp]⟩
/-- Four equiprobable collective special-unitary actions realize the projector. -/
theorem four_rotations : ∃ u v w : SU2,
    (4:ℂ)⁻¹ • (K (1:M)+K u.val+K v.val+K w.val)=pureDensity booleanSinglet := by
  refine ⟨⟨_,units pauliX (by simp)⟩,⟨_,units pauliY (by simp)⟩,⟨_,units pauliZ (by simp)⟩,?_⟩
  change (4:ℂ)⁻¹ • (K (1:M)+K (g pauliX)+K (g pauliY)+K (g pauliZ))=_
  rw [show K (1:M)=1 by simp [K],four,pure]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; norm_num
end Singlet
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
namespace Singlet
local notation "M" => Matrix Bool Bool ℂ
local notation "D" => Matrix (Bool×Bool) (Bool×Bool) ℂ
/-- Every exact product-operator expansion of the singlet projector has at least four terms. -/
theorem minimum_terms {J : Type*} [Fintype J] (w : J → ℂ) (A B : J → M)
    (eq : (∑ j,w j • (A j).kronecker (B j))=pureDensity booleanSinglet) : 4 ≤ Fintype.card J := by
  let R : D := fun i j => P (i.1,j.1) (i.2,j.2)
  let L : Matrix (Bool×Bool) J ℂ := fun i j => w j * A j i.1 i.2
  let H : Matrix J (Bool×Bool) ℂ := fun j i => B j i.1 i.2
  have factor : L*H=R := by
    rw [pure] at eq
    ext i j; rw [Matrix.mul_apply]
    have e := congrFun (congrFun eq (i.1,j.1)) (i.2,j.2)
    simpa [L,H,R,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.kronecker,smul_eq_mul,mul_assoc] using e
  have inv : R*((4:ℂ) • R)=1 := by
    ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.smul_apply]; cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [R,P,s,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.one_apply]
  have h := (Matrix.rank_mul_le_left R ((4:ℂ) • R)).trans (factor ▸ (Matrix.rank_mul_le_left L H).trans L.rank_le_card_width)
  simpa [inv] using h
end Singlet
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

/-- PDF p.23, (160)–(161): SU(2), specifically, has the singlet as its unique
normalized Bose density. Its raw collective Haar projector is the singlet projector. -/
theorem _root_.solution (mu : Measure (Matrix.specialUnitaryGroup Bool ℂ))
    [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu] :
    collectiveSU2Average mu = pureDensity booleanSinglet ∧
      ∀ rho : Mat (Bool × Bool), Bose (collectiveSU2Average mu) rho ↔ rho = pureDensity booleanSinglet := by
  rw [Singlet.average mu,Singlet.pure]
  exact ⟨rfl,Singlet.supported⟩

end QAlgorithms.Papers.Independent.Extend50.P47

end
