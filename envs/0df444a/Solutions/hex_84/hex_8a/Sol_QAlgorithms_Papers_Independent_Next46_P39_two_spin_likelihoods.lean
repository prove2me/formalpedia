-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.two_spin_likelihoods
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T18:52:33.725092+00:00
-- url     : https://prove2.me/submissions/3fcaaaca-44b7-49eb-85c8-0da3f4d4ad31

import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]


namespace SpinProof
open Matrix
open scoped InnerProductSpace MatrixOrder
abbrev B := Fin 2 × Fin 2
abbrev M := Matrix B B ℂ
abbrev T := Matrix (Fin 2) (Fin 2) ℂ
def swap : M := Matrix.of fun i j => if (i.2,i.1) = j then 1 else 0
def rot : T := !![3/5,4/5;-(4/5),3/5]
def ph : T := !![(3+4*Complex.I)/5,0;0,(3-4*Complex.I)/5]
def turn : SpinGroup :=
  ⟨rot,by
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · change rotᴴ * rot = 1 ∧ rot * rotᴴ = 1
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [mul_apply,Fin.sum_univ_two,rot,one_apply,map_ofNat]
    · norm_num [det_fin_two,rot]⟩
def phase : SpinGroup :=
  ⟨ph,by
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · change phᴴ * ph = 1 ∧ ph * phᴴ = 1
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [mul_apply,Fin.sum_univ_two,ph,one_apply,map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
    · norm_num [det_fin_two,ph]; ring_nf; norm_num [Complex.I_sq]⟩
lemma swapComm (g : SpinGroup) : spinAction g * swap = swap * spinAction g := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> simp [mul_apply,Fintype.sum_prod_type,swap,spinAction,kroneckerMap_apply,mul_ite,ite_mul,mul_comm]
lemma unit (g : SpinGroup) : (spinAction g)ᴴ * spinAction g = 1 := by
  have e : (g : T)ᴴ * (g : T) = 1 := g.property.1.1
  unfold spinAction Matrix.kronecker
  rw [conjTranspose_kronecker,← mul_kronecker_mul,e,one_kronecker_one]
lemma cont : Continuous spinAction := by
  apply continuous_matrix
  intro i j
  simp only [spinAction,kroneckerMap_apply]
  exact (continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _)
def z (a : B) := spinAction phase a a
lemma diagphase : spinAction phase = diagonal z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [diagonal_apply,z,spinAction,phase,ph,kroneckerMap_apply]
lemma kill (Y : M) (h : spinAction phase * Y = Y * spinAction phase)
    (a b : B) (hneq : z a ≠ z b) : Y a b = 0 := by
  rw [diagphase] at h
  have e := congrArg (fun Z : M => Z a b) h
  simp only [diagonal_mul,mul_diagonal] at e
  exact (mul_eq_zero.mp (show (z a - z b) * Y a b = 0 by rw [sub_mul,e,mul_comm (Y a b),sub_self])).resolve_left (sub_ne_zero.mpr hneq)

set_option maxHeartbeats 2200000 in
lemma vanish (Y : M) (h : ∀ g, spinAction g * Y = Y * spinAction g)
    (ht : Y.trace = 0) (hs : (swap * Y).trace = 0) : Y = 0 := by
  have h01 := kill Y (h phase) (0,0) (0,1) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h02 := kill Y (h phase) (0,0) (1,0) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h03 := kill Y (h phase) (0,0) (1,1) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h10 := kill Y (h phase) (0,1) (0,0) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h13 := kill Y (h phase) (0,1) (1,1) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h20 := kill Y (h phase) (1,0) (0,0) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h23 := kill Y (h phase) (1,0) (1,1) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h30 := kill Y (h phase) (1,1) (0,0) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h31 := kill Y (h phase) (1,1) (0,1) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have h32 := kill Y (h phase) (1,1) (1,0) (by norm_num [z,spinAction,phase,ph,kroneckerMap_apply,Complex.ext_iff,Complex.div_re,Complex.div_im])
  have a0 := congrArg (fun Z : M => Z (0,0) (0,1)) (h turn)
  have a1 := congrArg (fun Z : M => Z (0,0) (1,0)) (h turn)
  have a2 := congrArg (fun Z : M => Z (0,0) (1,1)) (h turn)
  have a3 := congrArg (fun Z : M => Z (0,1) (0,0)) (h turn)
  norm_num [trace,swap,mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,spinAction,turn,rot,kroneckerMap_apply,h01,h02,h03,h10,h13,h20,h23,h30,h31,h32] at a0 a1 a2 a3 ht hs
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rw [Matrix.zero_apply]
  · change Y (0,0) (0,0) = 0
    linear_combination (-25/72) * a0 + (-25/72) * a1 + (-25/48) * a2 + (1/6) * ht + (1/6) * hs
  · exact h01
  · exact h02
  · exact h03
  · exact h10
  · change Y (0,1) (0,1) = 0
    linear_combination (25/72) * a0 + (-25/36) * a1 + (-25/96) * a2 + (25/24) * a3 + (1/3) * ht + (-1/6) * hs
  · change Y (0,1) (1,0) = 0
    linear_combination (-25/36) * a0 + (25/72) * a1 + (-25/96) * a2 + (25/24) * a3 + (-1/6) * ht + (1/3) * hs
  · exact h13
  · exact h20
  · change Y (1,0) (0,1) = 0
    linear_combination (25/18) * a0 + (25/72) * a1 + (-25/96) * a2 + (-25/24) * a3 + (-1/6) * ht + (1/3) * hs
  · change Y (1,0) (1,0) = 0
    linear_combination (25/72) * a0 + (25/18) * a1 + (-25/96) * a2 + (-25/24) * a3 + (1/3) * ht + (-1/6) * hs
  · exact h23
  · exact h30
  · exact h31
  · exact h32
  · change Y (1,1) (1,1) = 0
    linear_combination (-25/72) * a0 + (-25/72) * a1 + (25/24) * a2 + (1/6) * ht + (1/6) * hs

variable {dg : Measure SpinGroup}
def orbit (X : M) (g : SpinGroup) := spinAction g * X * (spinAction g)ᴴ
lemma intg (hp : dg Set.univ = 1) (X : M) : Integrable (orbit X) dg := by
  letI : IsProbabilityMeasure dg := ⟨hp⟩
  have hc : Continuous (orbit X) := (cont.mul continuous_const).mul cont.star
  apply (integrable_const (μ:=dg) X).mono hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro g
  let W : unitary M := ⟨spinAction g,unit g,by
    change spinAction g * (spinAction g)ᴴ = 1
    exact mul_eq_one_comm.mp (unit g)⟩
  have e : ‖orbit X g‖ = ‖X‖ :=
    (CStarRing.norm_mul_coe_unitary (spinAction g * X) (star W)).trans
      (CStarRing.norm_coe_unitary_mul W X)
  exact e.le
def mean (dg : Measure SpinGroup) (X : M) := ∫ g, orbit X g ∂dg

lemma avgComm (hp : dg Set.univ = 1) (hl : ∀ h, Measure.map (fun g => h*g) dg = dg)
    (X : M) (g : SpinGroup) : spinAction g * mean dg X = mean dg X * spinAction g := by
  let L : M →ₗ[ℂ] M :=
    { toFun := fun Y => spinAction g * Y * (spinAction g)ᴴ
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have e (h : SpinGroup) : L (orbit X h) = orbit X (g*h) := by
    have u : spinAction (g*h) = spinAction g * spinAction h :=
      Matrix.mul_kronecker_mul (g : T) (h : T) (g : T) (h : T)
    change spinAction g * orbit X h * (spinAction g)ᴴ = _
    simp only [orbit,u,conjTranspose_mul,Matrix.mul_assoc]
  have hh : L.toContinuousLinearMap (mean dg X) = mean dg X := by
    unfold mean
    rw [← L.toContinuousLinearMap.integral_comp_comm (intg hp X)]
    change (∫ h, L (orbit X h) ∂dg) = _
    simp_rw [e]
    have m : Measurable (fun h => g*h) := (continuous_const.mul continuous_id).measurable
    have a := integral_map (μ:=dg) m.aemeasurable (f:=orbit X)
      (by rw [hl]; exact (intg hp X).aestronglyMeasurable)
    rw [hl] at a
    exact a.symm
  change spinAction g * mean dg X * (spinAction g)ᴴ = mean dg X at hh
  simpa only [Matrix.mul_assoc,unit,Matrix.mul_one] using congrArg (fun Z => Z * spinAction g) hh

lemma pairMean (hp : dg Set.univ = 1) (X Y : M)
    (hy : ∀ g, spinAction g * Y = Y * spinAction g) :
    (Y * mean dg X).trace = (Y * X).trace := by
  letI : IsProbabilityMeasure dg := ⟨hp⟩
  let L : M →ₗ[ℂ] ℂ :=
    { toFun := fun Z => (Y * Z).trace
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  have e (g : SpinGroup) : L (orbit X g) = (Y * X).trace := by
    change (Y * (spinAction g * X * (spinAction g)ᴴ)).trace = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hy,trace_mul_cycle,← Matrix.mul_assoc,unit,Matrix.one_mul]
  change L.toContinuousLinearMap (mean dg X) = _
  rw [mean,← L.toContinuousLinearMap.integral_comp_comm (intg hp X)]
  change (∫ g, L (orbit X g) ∂dg) = _
  simp_rw [e]
  simp
lemma swapTr : swap.trace = 2 := by
  rw [trace,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  norm_num [swap,Fin.sum_univ_two]
lemma oneTr : (1 : M).trace = 4 := by norm_num [B]
lemma trMean (hp : dg Set.univ = 1) (X : M) : (mean dg X).trace = X.trace := by
  simpa using pairMean hp X 1 (by simp)
lemma seed_iff (hp : dg Set.univ = 1) (hl : ∀ h, Measure.map (fun g => h*g) dg = dg)
    (X : M) : SpinSeed dg X ↔ X.PosSemidef ∧ X.trace = 4 ∧ (swap * X).trace = 2 := by
  constructor
  · intro h
    have e : mean dg X = 1 := h.2.2.2
    rw [← trMean hp X,← pairMean hp X swap swapComm,e,Matrix.mul_one,oneTr,swapTr]
    exact ⟨h.1,rfl,rfl⟩
  · rintro ⟨hx,ht,hs⟩
    refine ⟨hx,((cont.mul continuous_const).mul cont.star).measurable,intg hp X,?_⟩
    change mean dg X = 1
    apply sub_eq_zero.mp
    apply vanish
    · intro g
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,avgComm hp hl]
    · rw [trace_sub,trMean hp,ht,oneTr,sub_self]
    · rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,pairMean hp X swap swapComm,hs,swapTr,sub_self]
end SpinProof
namespace SpinProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {dg : Measure SpinGroup}
def w (a b c : ℝ) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 (fun i => if i=(0,0) then (a:ℂ) else if i=(0,1) then (b:ℂ) else if i=(1,0) then (c:ℂ) else 0)
lemma form (X : M) (a b c : ℝ) :
    (X * pureDensity (w a b c)).trace.re =
    a*(a*(X (0,0) (0,0)).re + b*(X (0,0) (0,1)).re + c*(X (0,0) (1,0)).re) +
    b*(a*(X (0,1) (0,0)).re + b*(X (0,1) (0,1)).re + c*(X (0,1) (1,0)).re) +
    c*(a*(X (1,0) (0,0)).re + b*(X (1,0) (0,1)).re + c*(X (1,0) (1,0)).re) := by
  change (X * vecMulVec (w a b c).ofLp (star (w a b c).ofLp)).trace.re = _
  rw [mul_vecMulVec,trace_vecMulVec]
  simp [w,mulVec,dotProduct,B,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring
lemma vals (X : M) (ht : X.trace = 4) (hs : (swap * X).trace = 2) :
    (X (0,0) (0,0)).re + (X (0,1) (0,1)).re + (X (1,0) (1,0)).re + (X (1,1) (1,1)).re = 4 ∧
    (X (0,0) (0,0)).re + (X (0,1) (1,0)).re + (X (1,0) (0,1)).re + (X (1,1) (1,1)).re = 2 := by
  have h := congrArg Complex.re ht
  have k := congrArg Complex.re hs
  norm_num [trace,B,swap,mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] at h k
  constructor <;> linarith
lemma qpos (X : M) (h : X.PosSemidef) (b c : ℝ) :
    0 ≤ b*(b*(X (0,1) (0,1)).re + c*(X (0,1) (1,0)).re) +
      c*(b*(X (1,0) (0,1)).re + c*(X (1,0) (1,0)).re) := by
  have e := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (w 0 b c).ofLp)).1
  have hq := form X 0 b c
  change (X * vecMulVec (w 0 b c).ofLp (star (w 0 b c).ofLp)).trace.re = _ at hq
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hq
  rw [hq] at e
  simpa using e
lemma atKet (X : M) (i : B) : likelihood X (pureDensity (ket i)) = (X i i).re := by
  change (X * vecMulVec (ket i).ofLp (star (ket i).ofLp)).trace.re = _
  rw [mul_vecMulVec,trace_vecMulVec]
  simp [ket,dotProduct,mulVec,Pi.single_apply,mul_ite,ite_mul,apply_ite (starRingEnd ℂ),ite_mul,ite_add,add_ite]
lemma upper2 (X : M) (hx : X.PosSemidef) (ht : X.trace = 4) (hs : (swap * X).trace = 2) :
    likelihood X (pureDensity (ket (0,0))) ≤ 3 ∧
    likelihood X (pureDensity (ket (0,1))) ≤ (1+Real.sqrt 3)^2/2 := by
  rw [atKet,atKet]
  obtain ⟨h,k⟩ := vals X ht hs
  have h0 := (Complex.nonneg_iff.mp (hx.diag_nonneg : 0 ≤ X (0,0) (0,0))).1
  have h1 := (Complex.nonneg_iff.mp (hx.diag_nonneg : 0 ≤ X (1,1) (1,1))).1
  constructor
  · linarith [qpos X hx 1 1]
  · let r := Real.sqrt 3
    have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : 0 < r := by unfold r; positivity
    have e := qpos X hx (1-r) (1+r)
    have b : 0 ≤ (4-2*r)*(X (0,1) (0,1)).re + (4+2*r)*(X (1,0) (1,0)).re -
        2*((X (0,1) (1,0)).re+(X (1,0) (0,1)).re) := by
      linear_combination e + ((X (0,1) (0,1)).re + (X (1,0) (1,0)).re -
        (X (0,1) (1,0)).re - (X (1,0) (0,1)).re)*hr
    change _ ≤ (1+r)^2/2
    apply le_of_mul_le_mul_left _ hp
    nlinarith [congrArg (fun t => r*t) h, mul_nonneg hp.le h0,mul_nonneg hp.le h1,
      congrArg (fun t => r*t) hr]

lemma rankSeed (hp : dg Set.univ = 1) (hl : ∀ h, Measure.map (fun g => h*g) dg = dg)
    (a b c : ℝ) (ht : a^2+b^2+c^2=4) (hs : a^2+2*b*c=2) :
    SpinSeed dg (pureDensity (w a b c)) := by
  apply (seed_iff hp hl _).mpr
  refine ⟨posSemidef_vecMulVec_self_star (w a b c).ofLp,?_,?_⟩
  · have e := congrArg Complex.ofReal ht
    push_cast at e
    simp [pureDensity,trace,w,B,Fintype.sum_prod_type,Fin.sum_univ_two]
    linear_combination e
  · have e := congrArg Complex.ofReal hs
    push_cast at e
    simp [pureDensity,trace,w,B,swap,mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    linear_combination e

lemma ketGain (a b c : ℝ) :
    likelihood (pureDensity (w a b c)) (pureDensity (ket (0,0))) = a^2 ∧
    likelihood (pureDensity (w a b c)) (pureDensity (ket (0,1))) = b^2 := by
  rw [atKet,atKet]
  simp [pureDensity,w,pow_two]
lemma opt : optimalSpin = w 0 ((1+Real.sqrt 3)*Real.sqrt 2/4) ((Real.sqrt 3-1)*Real.sqrt 2/4) := by
  have h : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [optimalSpin,tripletZero,w,QAlgorithms.Papers.Independent.Frontier18.P14.singlet,ket,EuclideanSpace.single_apply] <;>
    field_simp <;> ring_nf <;> rw [h] <;> ring
variable {A : Type*} [Fintype A] [DecidableEq A]
lemma traceBound (X : Matrix A A ℂ) (h : X.PosSemidef) :
    X ≤ X.trace.re • (1 : Matrix A A ℂ) := by
  let V := (h.1.eigenvectorUnitary : Matrix A A ℂ)
  let D := diagonal (RCLike.ofReal ∘ h.1.eigenvalues : A → ℂ)
  have e : X = V * D * Vᴴ := h.1.spectral_theorem
  have hp : (X.trace.re • (1 : Matrix A A ℂ) - D).PosSemidef := by
    have eq : X.trace.re • (1 : Matrix A A ℂ) - D =
        diagonal (fun i => (X.trace.re : ℂ) - (h.1.eigenvalues i:ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D,one_apply,hij]
    rw [eq]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ (X.trace.re : ℂ) - (h.1.eigenvalues i:ℂ)
    rw [sub_nonneg,Complex.real_le_real]
    have et : X.trace.re = ∑ j, h.1.eigenvalues j := by
      conv => lhs; rw [h.1.trace_eq_sum_eigenvalues]
      simp
    rw [et]
    exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)
  have q := hp.mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,← e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show V * Vᴴ = 1 from h.1.eigenvectorUnitary.property.2] at q
  exact sub_nonneg.mp q.nonneg

lemma universal (X Z : M) (hx : X.PosSemidef) (ht : X.trace = 4) (hz : IsDensityMatrix Z) :
    likelihood X Z ≤ 4 := by
  have hb := traceBound X hx
  rw [ht] at hb
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.1.nonneg
  change Z = Fᴴ * F at hF
  have hp := ((sub_nonneg.mpr hb).posSemidef.mul_mul_conjTranspose_same F).trace_nonneg
  rw [trace_mul_cycle,← hF,trace_mul_comm,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,
    trace_smul,hz.2,Complex.nonneg_iff] at hp
  simpa [likelihood,effectProb] using hp.1

lemma optGain (b c : ℝ) (hn : b^2+c^2=1) :
    IsState (w 0 b c) ∧ IsDensityMatrix (pureDensity (w 0 b c)) ∧
      likelihood (pureDensity (w 0 (2*b) (2*c))) (pureDensity (w 0 b c)) = 4 := by
  have h : (pureDensity (w 0 b c)).trace = 1 := by
    have e := congrArg Complex.ofReal hn
    push_cast at e
    simp [pureDensity,trace,w,B,Fintype.sum_prod_type,Fin.sum_univ_two]
    linear_combination e
  refine ⟨?_,⟨posSemidef_vecMulVec_self_star (w 0 b c).ofLp,h⟩,?_⟩
  · have e : ⟪w 0 b c,w 0 b c⟫_ℂ = 1 := by
      change (vecMulVec (w 0 b c).ofLp (star (w 0 b c).ofLp)).trace = 1 at h
      rw [trace_vecMulVec] at h
      exact h
    have he := congrArg Complex.re e
    simp at he
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at he
    unfold IsState
    nlinarith [norm_nonneg (w 0 b c)]
  · unfold likelihood effectProb
    rw [form]
    simp [pureDensity,w]
    linear_combination 4*(b^2+c^2+1)*hn
end SpinProof
open SpinProof

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]

/-- PDF pp.10–11, Consequence I: likelihoods for the actual tensor-square
SU(2) action. All values are densities for normalized group Haar, including
when the state has a stabilizer. No direction-fidelity claim is made. -/
theorem solution (dg : Measure SpinGroup)
    (hprob : dg Set.univ = 1)
    (hleft : ∀ h, Measure.map (fun g => h * g) dg = dg)
    (hright : ∀ h, Measure.map (fun g => g * h) dg = dg) :
    SpinMaximum dg (QAlgorithms.ket (0, 0)) 3 ∧
    SpinMaximum dg (QAlgorithms.ket (0, 1)) ((1 + Real.sqrt 3) ^ 2 / 2) ∧
    QAlgorithms.IsState optimalSpin ∧ SpinMaximum dg optimalSpin 4 ∧
    (∀ rho Xi : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      QAlgorithms.IsDensityMatrix rho → SpinSeed dg Xi → likelihood Xi rho ≤ 4) := by
  let r := Real.sqrt 3
  let q := Real.sqrt 2
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : q^2 = 2 := Real.sq_sqrt (by norm_num)
  let b := (1+r)*q/4
  let c := (r-1)*q/4
  have hn : b^2+c^2 = 1 := by
    unfold b c
    linear_combination (r^2+1)/8*hq + hr/4
  have hc : 2*(2*b)*(2*c)=2 := by
    unfold b c
    linear_combination (r^2-1)/2*hq + hr
  have h0 := rankSeed hprob hleft r (q/2) (-(q/2)) (by nlinarith) (by nlinarith)
  have h1 := rankSeed hprob hleft 0 (2*b) (2*c) (by nlinarith) (by nlinarith)
  have univ (Z X : SpinProof.M) (hz : IsDensityMatrix Z) (hx : SpinSeed dg X) :
      likelihood X Z ≤ 4 :=
    universal X Z hx.1 ((seed_iff hprob hleft X).mp hx).2.1 hz
  have up (X : SpinProof.M) (hx : SpinSeed dg X) :=
    upper2 X hx.1 ((seed_iff hprob hleft X).mp hx).2.1 ((seed_iff hprob hleft X).mp hx).2.2
  rw [opt]
  obtain ⟨hnorm,hden,hgain⟩ := optGain b c hn
  refine ⟨⟨fun X hx => (up X hx).1,_,h0,(ketGain _ _ _).1.trans hr⟩,
    ⟨fun X hx => (up X hx).2,_,h1,(ketGain _ _ _).2.trans ?_⟩,hnorm,
    ⟨fun X hx => univ _ X hden hx,_,h1,hgain⟩,univ⟩
  change (2*((1+r)*q/4))^2 = (1+r)^2/2
  linear_combination (1+r)^2/4*hq

end
