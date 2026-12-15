-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.u2_zero_projector
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:41.686933+00:00
-- url     : https://prove2.me/submissions/7512e814-ac39-48a4-8fd7-adf53002c118

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47 Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace HaarTwirl
local notation "U2" => Matrix.unitaryGroup Bool ℂ
local notation "SU2" => Matrix.specialUnitaryGroup Bool ℂ
local notation "M" => Matrix Bool Bool ℂ
local notation "D" => Matrix (Bool×Bool) (Bool×Bool) ℂ
attribute [local instance] su2MeasurableSpace su2BorelSpace u2MeasurableSpace u2BorelSpace
def tensor (A : M) := A.kronecker A
def orbit (X : D) (A : M) := tensor A * X * (tensor A)ᴴ
private theorem phaseUnit {c : ℂ} (hc : ‖c‖=1) (u : U2) : c • u.val ∈ U2 := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_smul,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul,show u.val*u.valᴴ=1 from Unitary.coe_mul_star_self _]
  rw [mul_comm]; simp [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
private theorem phaseOrbit {c : ℂ} (hc : ‖c‖=1) (X : D) (A : M) : orbit X (c • A)=orbit X A := by
  have scale : tensor (c • A)=(c*c) • tensor A := by
    ext i j; change (c*A i.1 j.1)*(c*A i.2 j.2)=(c*c)*(A i.1 j.1*A i.2 j.2); ring
  let z := c*c
  have zn : ‖z‖=1 := by simp [z,norm_mul,hc]
  have e : star z*z=1 := by rw [mul_comm]; simp [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,zn]
  unfold orbit; rw [scale]; change (z • tensor A)*X*(z • tensor A)ᴴ=_
  rw [conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,e,one_smul]

theorem representative (u : U2) : ∃ v : SU2, ∃ c : ℂ, ‖c‖=1 ∧ v.val=c • u.val := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq u.val.det⁻¹ (by decide : 0 < 2)
  have hn := congrArg norm hc
  have hd : ‖u.val.det‖=1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary u.property)
  simp only [norm_pow,norm_inv,hd,inv_one] at hn
  have cn : ‖c‖=1 := by nlinarith [norm_nonneg c]
  refine ⟨⟨_,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨phaseUnit cn u,?_⟩⟩,c,cn,rfl⟩
  simp [Matrix.det_smul,hc,show u.val.det ≠ 0 by intro h; simp [h] at hd]

theorem zero (mu : Measure U2) [Measure.IsHaarMeasure mu] : (∫ u, tensor u.val ∂mu)=0 := by
  let i : U2 := ⟨Complex.I • (1:M),phaseUnit (c:=Complex.I) (by simp) 1⟩
  have act (u : U2) : tensor (i*u).val = -(tensor u.val) := by
    change tensor ((Complex.I • (1:M))*u.val)=_
    simp [tensor,Matrix.smul_mul,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  have h := integral_mul_left_eq_self (μ:=mu) (fun u : U2 => tensor u.val) i
  simp only [act,integral_neg] at h
  ext a b; exact neg_eq_self.mp (congrFun (congrFun h a) b)

private theorem compactU : IsCompact (U2 : Set M) := by
  apply (isCompact_closedBall (0:M) 1).of_isClosed_subset (isClosed_unitary (R:=M))
  intro u hu; simpa [Metric.mem_closedBall,CStarRing.norm_of_mem_unitary hu]
private local instance : CompactSpace U2 := isCompact_iff_compactSpace.mp compactU
private local instance : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact ((U2 : Set M) ∩ {u : M | u.det=1})
  exact compactU.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem same (mu : Measure U2) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
    (nu : Measure SU2) [Measure.IsHaarMeasure nu] [IsProbabilityMeasure nu] (X : D) :
    (∫ u, orbit X u.val ∂mu) = ∫ v, orbit X v.val ∂nu := by
  letI : Measure.IsMulRightInvariant mu := ⟨fun g => by
    letI : IsProbabilityMeasure (mu.map (· * g)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  let f (u : U2) (v : SU2) := orbit X (u.val*v.val)
  have cont : Continuous f.uncurry := by
    have t : Continuous tensor := by apply continuous_matrix; intro a b; change Continuous (fun m : M => m a.1 b.1*m a.2 b.2); fun_prop
    unfold Function.uncurry f orbit
    fun_prop
  have left (u : U2) : (∫ v, f u v ∂nu) = ∫ v, orbit X v.val ∂nu := by
    obtain ⟨w,c,hc,hw⟩ := representative u
    have eq (v : SU2) : f u v=orbit X (w*v).val := by
      change _ = orbit X (w.val*v.val)
      rw [hw,Matrix.smul_mul,phaseOrbit hc]
    simp only [eq]
    exact integral_mul_left_eq_self (μ:=nu) (fun v : SU2 => orbit X v.val) w
  have right (v : SU2) : (∫ u, f u v ∂mu) = ∫ u, orbit X u.val ∂mu :=
    integral_mul_right_eq_self (μ:=mu) (fun u : U2 => orbit X u.val) ⟨v.val,v.property.1⟩
  have h := integral_integral_swap_of_hasCompactSupport (μ:=mu) (ν:=nu) cont (HasCompactSupport.of_compactSpace _)
  simpa only [left,right,integral_const,probReal_univ,one_smul] using h.symm
end HaarTwirl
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

/-- PDF p.24, (171): the normalized U(2) Haar Bose average vanishes. -/
theorem _root_.solution (mu : Measure (Matrix.unitaryGroup Bool ℂ))
    [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu] :
    (∫ U, Matrix.kronecker (U : Mat Bool) (U : Mat Bool) ∂mu) = 0 ∧
    ∀ rho : Mat (Bool × Bool), IsDensityMatrix rho →
      controlReturnProbability (∫ U, Matrix.kronecker (U : Mat Bool) (U : Mat Bool) ∂mu) rho = 0 ∧
      ∀ nu : Measure (Matrix.specialUnitaryGroup Bool ℂ),
        Measure.IsHaarMeasure nu → IsProbabilityMeasure nu →
        (∫ U, (Matrix.kronecker (U : Mat Bool) (U : Mat Bool)) * rho *
          (Matrix.kronecker (U : Mat Bool) (U : Mat Bool))ᴴ ∂mu) =
        (∫ U, (Matrix.kronecker (U : Mat Bool) (U : Mat Bool)) * rho *
          (Matrix.kronecker (U : Mat Bool) (U : Mat Bool))ᴴ ∂nu) := by
  have zero : (∫ U, Matrix.kronecker (U : Mat Bool) (U : Mat Bool) ∂mu) = 0 := HaarTwirl.zero mu
  refine ⟨zero,fun rho _ => ⟨?_,?_⟩⟩
  · rw [zero]; simp [controlReturnProbability,effectProb]
  · intro nu hn hp
    exact HaarTwirl.same mu nu rho

end QAlgorithms.Papers.Independent.Extend50.P47

end
