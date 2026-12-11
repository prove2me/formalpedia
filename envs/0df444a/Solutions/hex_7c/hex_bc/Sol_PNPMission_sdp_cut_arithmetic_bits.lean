-- Prove2me | solution 1 for PNPMission.sdp_cut_arithmetic_bits
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T12:17:39.355008+00:00
-- url     : https://prove2.me/submissions/844b0880-afe2-43f8-a7e5-bb48b2500659

import Mathlib
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
import Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration
import Definitions.hex_22.hex_b0.Def_PNPMission_SDP_RationalArithmeticBounds
open Matrix PNPMission.BHPZLink PNPMission.Ellipsoid PNPMission.RationalArithmeticBounds
namespace PNPMission.Ellipsoid

/-- `nat_cast_le_two_pow` is a helper from the repo's precision-bits module. -/
theorem nat_cast_le_two_pow (n : ℕ) : (n:ℚ) ≤ (2:ℚ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1:ℚ) ≤ (2:ℚ)^n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    nlinarith

theorem rat_num_abs_cast (q : ℚ) : (q.num.natAbs:ℚ)=|q| *(q.den:ℚ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ (q.den:ℚ))]

end PNPMission.Ellipsoid

/- Size bounds for reduced rational arithmetic and finite sums.
They bound values and arithmetic operands, not a TM2 implementation. -/

open Matrix PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair
namespace PNPMission.RationalArithmeticBounds

def Bound (q : ℚ) (B : ℕ) : Prop := q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B

theorem Bound.mono {q : ℚ} {A B : ℕ} (h : Bound q A) (hAB : A ≤ B) : Bound q B := by
  have hp : (2:ℕ)^A ≤ 2^B := pow_le_pow_right₀ (by norm_num) hAB
  exact ⟨h.1.trans hp,h.2.trans hp⟩

theorem zero_bound : Bound 0 0 := by norm_num [Bound]
theorem one_bound : Bound 1 0 := by norm_num [Bound]

theorem natCast_bound (n B : ℕ) (h : n ≤ 2^B) : Bound (n:ℚ) B := by
  constructor
  · simpa using h
  · simpa using (Nat.one_le_two_pow : 1 ≤ 2^B)

theorem neg_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Bound (-q) B := by
  simpa only [Bound,Rat.neg_num,Rat.neg_den,Int.natAbs_neg] using h

theorem inv_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Bound q⁻¹ B := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    have hs : q.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split_ifs <;> omega
    exact (Nat.mul_le_mul_right q.den hs).trans (by simpa using h.2)
  · rw [Rat.den_inv]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact h.1

theorem mul_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q*r) (A+B) := by
  constructor
  · calc (q*r).num.natAbs ≤ q.num.natAbs*r.num.natAbs := rat_mul_num_bound q r
      _ ≤ 2^A*2^B := Nat.mul_le_mul hq.1 hr.1
      _ = _ := (pow_add _ _ _).symm
  · calc (q*r).den ≤ q.den*r.den := rat_mul_den_bound q r
      _ ≤ 2^A*2^B := Nat.mul_le_mul hq.2 hr.2
      _ = _ := (pow_add _ _ _).symm

theorem div_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q/r) (A+B) := by
  simpa only [div_eq_mul_inv] using mul_bound hq (inv_bound hr)

theorem add_num_bound (q r : ℚ) :
    (q+r).num.natAbs ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := by
  rw [Rat.num_add]
  exact (Int.natAbs_ediv_le_natAbs _ _).trans (by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
      Int.natAbs_add_le (q.num*(r.den:ℤ)) (r.num*(q.den:ℤ)))

theorem add_den_bound (q r : ℚ) : (q+r).den ≤ q.den*r.den := by
  rw [Rat.den_add]
  exact Nat.div_le_self _ _

theorem add_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q+r) (A+B+1) := by
  have hp : (2:ℕ)^(A+B) ≤ 2^(A+B+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · calc (q+r).num.natAbs ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := add_num_bound q r
      _ ≤ 2^A*2^B+2^B*2^A := Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hr.1 hq.2)
      _ = _ := by rw [pow_add,pow_add,pow_succ]; ring
  · exact (add_den_bound q r).trans ((Nat.mul_le_mul hq.2 hr.2).trans (by simpa only [← pow_add] using hp))

theorem sub_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q-r) (A+B+1) := by
  simpa only [sub_eq_add_neg] using add_bound hq (neg_bound hr)

theorem pow_bound {q : ℚ} {B : ℕ} (h : Bound q B) (n : ℕ) : Bound (q^n) (n*B) := by
  induction n with
  | zero => simpa using one_bound
  | succ n ih =>
    have hh := mul_bound ih h
    simpa only [pow_succ,Nat.succ_mul] using hh

theorem list_sum_bound (L : List ℚ) (B : ℕ) (h : ∀ q ∈ L,Bound q B) : Bound L.sum (L.length*(B+1)) := by
  induction L with
  | nil => simpa using zero_bound
  | cons q L ih =>
    have hh := add_bound (h q (by simp)) (ih (by intro r hr; exact h r (by simp [hr])))
    simp only [List.sum_cons,List.length_cons]
    convert hh using 1
    all_goals ring

theorem fin_sum_bound {k : ℕ} (f : Fin k → ℚ) (B : ℕ) (h : ∀ i,Bound (f i) B) :
    Bound (∑ i,f i) (k*(B+1)) := by
  have hh := list_sum_bound (List.ofFn f) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact h i)
  simpa only [List.sum_ofFn,List.length_ofFn] using hh

theorem abs_le_pow {q : ℚ} {B : ℕ} (h : Bound q B) : |q| ≤ (2:ℚ)^B := by
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : |q| *(q.den:ℚ) ≤ (2:ℚ)^B := by
    rw [← PNPMission.Ellipsoid.rat_num_abs_cast]
    exact_mod_cast h.1
  have hh := mul_le_mul_of_nonneg_left hd (abs_nonneg q)
  nlinarith

theorem ceil_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Nat.ceil q ≤ 2^B := by
  apply Nat.ceil_le.mpr
  have hh := (le_abs_self q).trans (abs_le_pow h)
  exact_mod_cast hh

theorem digits_bound {q : ℚ} {B : ℕ} (h : Bound q B) :
    (Nat.digits 2 q.num.natAbs).length ≤ B+1 ∧ (Nat.digits 2 q.den).length ≤ B+1 := by
  have hp : (2:ℕ)^B < 2^(B+1) := by rw [pow_succ]; have hh : 1 ≤ 2^B := Nat.one_le_two_pow; omega
  constructor
  · exact (Nat.digits_length_le_iff (by norm_num) _).mpr (h.1.trans_lt hp)
  · exact (Nat.digits_length_le_iff (by norm_num) _).mpr (h.2.trans_lt hp)

theorem ratBits_bound {q : ℚ} {B : ℕ} (h : Bound q B) : (ratBits q).length ≤ 4*B+7 := by
  obtain ⟨hn,hd⟩ := digits_bound h
  rw [ratBits_length]
  omega

theorem bound_of_ratBits_length {q : ℚ} {B : ℕ} (h : (ratBits q).length ≤ B) : Bound q B := by
  rw [ratBits_length] at h
  have hn : (Nat.digits 2 q.num.natAbs).length ≤ B := by omega
  have hd : (Nat.digits 2 q.den).length ≤ B := by omega
  exact ⟨((Nat.digits_length_le_iff (by norm_num) _).mp hn).le,
    ((Nat.digits_length_le_iff (by norm_num) _).mp hd).le⟩

theorem mkRat_bound (z : ℤ) (d B : ℕ) (hd : 0 < d)
    (hn : z.natAbs ≤ 2^B) (hden : d ≤ 2^B) : Bound (mkRat z d) B := by
  constructor
  · rw [Rat.num_mkRat,if_neg (Nat.ne_of_gt hd)]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans hn
  · rw [Rat.den_mkRat,if_neg (Nat.ne_of_gt hd)]
    exact (Nat.div_le_self _ _).trans hden

end PNPMission.RationalArithmeticBounds
/- Polynomial size bounds for the actual integer square-root construction.
No statement here constructs a polynomial-time TM2 machine. -/

open PNPMission.RationalArithmeticBounds
namespace PNPMission.RationalSqrt

theorem precision_argument_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    Bound ((q+1)/(eps*q)) (2*B+E+1) := by
  have hh := div_bound (add_bound hq one_bound) (mul_bound he hq)
  convert hh using 1
  all_goals ring

theorem precision_size_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    precision q eps ≤ 2^(2*B+E+2) := by
  have hc := ceil_bound (precision_argument_bound hq he)
  have hp : (1:ℕ) ≤ 2^(2*B+E+1) := Nat.one_le_two_pow
  unfold precision
  have hh : (2:ℕ)^(2*B+E+2)=2^(2*B+E+1)*2 := by
    rw [show 2*B+E+2=(2*B+E+1)+1 by omega,pow_succ]
  rw [hh]
  omega

/-- Bounds the integer radicand, its computed numerator and denominator. -/
theorem upperSqrt_work_bounds (q : ℚ) (B scale S : ℕ) (hq : Bound q B) (hs : scale ≤ 2^S) :
    q.num.toNat*q.den*scale^2 ≤ 2^(2*B+2*S) ∧
    Nat.sqrt (q.num.toNat*q.den*scale^2)+1 ≤ 2^(2*B+2*S+1) ∧
    q.den*scale ≤ 2^(B+S) := by
  have ht : q.num.toNat ≤ q.num.natAbs := by
    have hh := Int.toNat_add_toNat_neg_eq_natAbs q.num
    omega
  have hT : q.num.toNat*q.den*scale^2 ≤ 2^(2*B+2*S) := by
    calc q.num.toNat*q.den*scale^2 ≤ (2^B*2^B)*(2^S)^2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (ht.trans hq.1) hq.2)
            (pow_le_pow_left₀ (Nat.zero_le scale) hs 2)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; ring
  have hp : (1:ℕ) ≤ 2^(2*B+2*S) := Nat.one_le_two_pow
  refine ⟨hT,?_,?_⟩
  · have hh := Nat.sqrt_le_self (q.num.toNat*q.den*scale^2)
    have he : (2:ℕ)^(2*B+2*S+1)=2^(2*B+2*S)*2 := pow_succ _ _
    rw [he]
    omega
  · calc q.den*scale ≤ 2^B*2^S := Nat.mul_le_mul hq.2 hs
      _ = _ := (pow_add _ _ _).symm

theorem upperSqrt_size_bound (q : ℚ) (B scale S : ℕ) (hq : Bound q B)
    (hscale : 0 < scale) (hs : scale ≤ 2^S) : Bound (upperSqrt q scale) (2*B+2*S+1) := by
  obtain ⟨hT,hn,hd⟩ := upperSqrt_work_bounds q B scale S hq hs
  have he : upperSqrt q scale=mkRat ((Nat.sqrt (q.num.toNat*q.den*scale^2)+1:ℕ):ℤ) (q.den*scale) := by
    rw [Rat.mkRat_eq_div]
    simp only [upperSqrt,Int.cast_natCast]
  rw [he]
  apply mkRat_bound _ _ _ (Nat.mul_pos q.den_pos hscale)
  · simpa only [Int.natAbs_natCast] using hn
  · exact hd.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem relativeUpperSqrt_work_bounds {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    q.num.toNat*q.den*(precision q eps)^2 ≤ 2^(6*B+2*E+4) ∧
    Nat.sqrt (q.num.toNat*q.den*(precision q eps)^2)+1 ≤ 2^(6*B+2*E+5) ∧
    q.den*precision q eps ≤ 2^(3*B+E+2) := by
  have hh := upperSqrt_work_bounds q B (precision q eps) (2*B+E+2) hq (precision_size_bound hq he)
  have h1 : 2*B+2*(2*B+E+2)=6*B+2*E+4 := by ring
  have h2 : 2*B+2*(2*B+E+2)+1=6*B+2*E+5 := by ring
  have h3 : B+(2*B+E+2)=3*B+E+2 := by ring
  simpa only [h1,h2,h3] using hh

/-- All inputs, including zero and negative q, satisfy this representation bound.
The analytic approximation theorem has its separate positivity hypotheses. -/
theorem relativeUpperSqrt_size_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    Bound (relativeUpperSqrt q eps) (6*B+2*E+5) := by
  have hh := upperSqrt_size_bound q B (precision q eps) (2*B+E+2) hq
    (precision_pos q eps) (precision_size_bound hq he)
  change Bound (upperSqrt q (precision q eps)) _
  convert hh using 1
  all_goals ring

end PNPMission.RationalSqrt
/- Polynomial representation bounds for raw rational cut arithmetic, given
bounds on its input center, factor and normal. Oracle and elimination temporaries
and polynomial-time TM2 implementations are not asserted here. -/

open Matrix PNPMission.RationalArithmeticBounds PNPMission.RationalSqrt
namespace PNPMission.Ellipsoid

theorem rational_sum_prefix_size (L : List ℚ) (B : ℕ) (h : ∀ q ∈ L,Bound q B) (n : ℕ) :
    Bound (L.take n).sum (L.length*(B+1)) :=
  (list_sum_bound (L.take n) B (fun q hq => h q (List.mem_of_mem_take hq))).mono
    (Nat.mul_le_mul_right (B+1) (List.length_take_le' n L))

theorem dimension_bound (k : ℕ) : Bound (k:ℚ) k :=
  natCast_bound k k (by exact_mod_cast nat_cast_le_two_pow k)

theorem rationalMu_size (k : ℕ) : Bound (rationalMu k) (2*k+3) := by
  have hh := inv_bound (mul_bound (natCast_bound 8 3 (by norm_num)) (pow_bound (dimension_bound k) 2))
  change Bound (1/(8*(k:ℚ)^2)) _
  simpa only [one_div,Nat.cast_ofNat,show 3+2*k=2*k+3 by omega] using hh

theorem normTolerance_size (k : ℕ) : Bound (rationalMu k/16) (2*k+7) := by
  have hh := div_bound (rationalMu_size k) (natCast_bound 16 4 (by norm_num))
  convert hh using 1
  all_goals ring

theorem rationalGamma_size (k : ℕ) : Bound (rationalGamma k) (2*k+6) := by
  have hh := add_bound one_bound (div_bound (rationalMu_size k) (natCast_bound 4 2 (by norm_num)))
  change Bound (1+rationalMu k/4) _
  convert hh using 1
  all_goals ring

theorem rationalBeta_size (k : ℕ) : Bound ((k:ℚ)/((k:ℚ)+1)) (2*k+1) := by
  have hh := div_bound (dimension_bound k) (add_bound (dimension_bound k) one_bound)
  convert hh using 1
  all_goals ring

theorem rationalAlpha_size (k : ℕ) : Bound (rationalAlpha k) (28*k+25) := by
  have hk2 := pow_bound (dimension_bound k) 2
  have hq := div_bound hk2 (sub_bound hk2 one_bound)
  have hh := relativeUpperSqrt_size_bound hq (normTolerance_size k)
  change Bound (relativeUpperSqrt ((k:ℚ)^2/((k:ℚ)^2-1)) (rationalMu k/16)) _
  convert hh using 1
  all_goals ring

theorem dotSelf_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    Bound (g ⬝ᵥ g) (k*(2*G+1)) := by
  have hh := fin_sum_bound (fun i => g i*g i) (2*G) (by
    intro i
    simpa only [two_mul] using mul_bound (hg i) (hg i))
  exact hh

def normalNormBits (k G : ℕ) := 6*(k*(2*G+1))+4*k+19

theorem normUpper_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    Bound (normUpper g) (normalNormBits k G) := by
  have hh := relativeUpperSqrt_size_bound (dotSelf_size g G hg) (normTolerance_size k)
  change Bound (relativeUpperSqrt (g ⬝ᵥ g) (rationalMu k/16)) _
  convert hh using 1
  all_goals unfold normalNormBits
  all_goals ring


theorem rationalStepMatrix_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    ∀ i j,Bound (rationalStepMatrix g i j) (stepMatrixBits k G) := by
  intro i j
  have hd : Bound ((1:Matrix (Fin k) (Fin k) ℚ) i j) 0 := by
    by_cases h : i=j
    · simpa only [Matrix.one_apply,if_pos h] using one_bound
    · simpa only [Matrix.one_apply,if_neg h] using zero_bound
  have h1 := mul_bound (rationalAlpha_size k) hd
  have h2 := mul_bound (div_bound (sub_bound (rationalBeta_size k) (rationalAlpha_size k)) (dotSelf_size g G hg))
    (mul_bound (hg i) (hg j))
  have hh := mul_bound (rationalGamma_size k) (add_bound h1 h2)
  simp only [rationalStepMatrix,Matrix.smul_apply,Matrix.add_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  convert hh using 1
  all_goals unfold stepMatrixBits
  all_goals ring

theorem rationalStepShift_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    ∀ i,Bound (rationalStepShift g i) (stepShiftBits k G) := by
  intro i
  have hh := mul_bound (neg_bound (inv_bound (mul_bound (add_bound (dimension_bound k) one_bound)
    (normUpper_size g G hg)))) (hg i)
  simp only [rationalStepShift,Pi.smul_apply,smul_eq_mul,one_div]
  convert hh using 1
  all_goals unfold stepShiftBits normalNormBits
  all_goals ring

theorem vecMul_size {k : ℕ} (a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) (A B : ℕ)
    (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B) :
    ∀ j,Bound ((a ᵥ* L) j) (k*(A+B+1)) := by
  intro j
  exact fin_sum_bound (fun i => a i*L i j) (A+B) (fun i => mul_bound (ha i) (hL i j))

theorem matrixMul_size {k : ℕ} (L T : Matrix (Fin k) (Fin k) ℚ) (B H : ℕ)
    (hL : ∀ i j,Bound (L i j) B) (hT : ∀ i j,Bound (T i j) H) :
    ∀ i j,Bound ((L*T) i j) (k*(B+H+1)) := by
  intro i j
  exact fin_sum_bound (fun l => L i l*T l j) (B+H) (fun l => mul_bound (hL i l) (hT l j))

theorem mulVec_size {k : ℕ} (L : Matrix (Fin k) (Fin k) ℚ) (v : Fin k → ℚ) (B H : ℕ)
    (hL : ∀ i j,Bound (L i j) B) (hv : ∀ i,Bound (v i) H) :
    ∀ i,Bound ((L *ᵥ v) i) (k*(B+H+1)) := by
  intro i
  exact fin_sum_bound (fun j => L i j*v j) (B+H) (fun j => mul_bound (hL i j) (hv j))


theorem rationalNextMatrix_size {k : ℕ} (a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (A B : ℕ) (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B) :
    ∀ i j,Bound (rationalNextMatrix a L i j) (nextFactorBits k A B) :=
  matrixMul_size L (rationalStepMatrix (a ᵥ* L)) B _ hL
    (rationalStepMatrix_size (a ᵥ* L) _ (vecMul_size a L A B ha hL))

theorem rationalNextCenter_size {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (A B C : ℕ) (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B)
    (hc : ∀ i,Bound (c i) C) :
    ∀ i,Bound (rationalNextCenter c a L i) (nextCenterBits k A B C) := by
  intro i
  exact add_bound (hc i) (mulVec_size L (rationalStepShift (a ᵥ* L)) B _ hL
    (rationalStepShift_size (a ᵥ* L) _ (vecMul_size a L A B ha hL)) i)

/-- Connects the temporary-value bounds to the actual mission encoding of
input values. No arithmetic-size hypothesis stronger than those lengths is used. -/
theorem rationalNext_from_encoded_inputs {k : ℕ} (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ)
    (ha : ∀ i,(PNPMission.BHPZLink.ratBits (a i)).length ≤ A)
    (hL : ∀ i j,(PNPMission.BHPZLink.ratBits (L i j)).length ≤ B)
    (hc : ∀ i,(PNPMission.BHPZLink.ratBits (c i)).length ≤ C) :
    (∀ i j,(PNPMission.BHPZLink.ratBits (rationalNextMatrix a L i j)).length ≤ 4*nextFactorBits k A B+7) ∧
    (∀ i,(PNPMission.BHPZLink.ratBits (rationalNextCenter c a L i)).length ≤ 4*nextCenterBits k A B C+7) := by
  constructor
  · intro i j
    exact ratBits_bound (rationalNextMatrix_size a L A B
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j)) i j)
  · intro i
    exact ratBits_bound (rationalNextCenter_size c a L A B C
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j))
      (fun i => bound_of_ratBits_length (hc i)) i)

end PNPMission.Ellipsoid

/-- One-step rational bit growth of the ellipsoid cut transition, in the mission encoding. -/
theorem solution {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ)
    (ha : ∀ i, (ratBits (a i)).length ≤ A)
    (hL : ∀ i j, (ratBits (L i j)).length ≤ B)
    (hc : ∀ i, (ratBits (c i)).length ≤ C) :
    (∀ i j, (ratBits (rationalNextMatrix a L i j)).length ≤ 4 * nextFactorBits k A B + 7) ∧
    (∀ i, (ratBits (rationalNextCenter c a L i)).length ≤ 4 * nextCenterBits k A B C + 7) := by
  constructor
  · intro i j
    exact ratBits_bound (rationalNextMatrix_size a L A B
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j)) i j)
  · intro i
    exact ratBits_bound (rationalNextCenter_size c a L A B C
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j))
      (fun i => bound_of_ratBits_length (hc i)) i)
