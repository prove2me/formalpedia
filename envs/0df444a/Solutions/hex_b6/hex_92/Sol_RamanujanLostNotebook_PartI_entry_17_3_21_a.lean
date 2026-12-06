-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_21_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:58:55.893515+00:00
-- url     : https://prove2.me/submissions/dc03be06-c5e7-4c91-b779-bd0dd10649c8

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_36.hex_d7.Def_RNotes_PartI_Chapter17_Entry_17_3_21_Modular
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_21_a`

Title: Degree-3 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.21, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

noncomputable section

private abbrev e21 (q : ℝ) : ℝ := qPochR q q

private lemma realPoch_eq21 (a q : ℝ) (hq : |q|<1) :
    realQPoch a q=qPochR a q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma e_ne21 (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (n : ℕ) (hn : n≠0) : e21 (q^n) ≠ 0 :=
  RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 n hn

/-- The theta squares in terms of the four Euler products. -/
private lemma thetaSquares21 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    thetaTwo q^2 = 4*Real.sqrt q*(e21 (q^4))^4/(e21 (q^2))^2 ∧
    thetaThree q^2 = (e21 (q^2))^10/((e21 q)^4*(e21 (q^4))^4) ∧
    thetaFour q^2 = (e21 q)^4/(e21 (q^2))^2 := by
  have hq : |q|<1 := by simpa [abs_of_pos h0] using h1
  have hq2 : |q^2|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hE1 : e21 q≠0 := by
    simpa only [pow_one] using e_ne21 q h0 h1 1 (by decide)
  have hE2 := e_ne21 q h0 h1 2 (by decide)
  have hE4 := e_ne21 q h0 h1 4 (by decide)
  have hodd := qPochR_self_even_odd q hq
  change e21 q=qPochR q (q^2)*e21 (q^2) at hodd
  have hv : qPochR q (q^2)=e21 q/e21 (q^2) :=
    (eq_div_iff hE2).2 hodd.symm
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  change e21 (-q)=qPochR (-q) (q^2)*e21 (q^2) at hn
  have hw0 := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2=q^4 by ring] at hw0
  have hw1 : e21 (q^4)=qPochR (-(q^2)) (q^2)*e21 (q^2) := hw0.symm
  have hw : qPochR (-(q^2)) (q^2)=e21 (q^4)/e21 (q^2) :=
    (eq_div_iff hE2).2 hw1.symm
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change e21 (-q)*e21 q*e21 (q^4)=e21 (q^2)^3 at hthree
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2)=e21 (q^2)^2/(e21 q*e21 (q^4)) := by
    apply (eq_div_iff (mul_ne_zero hE1 hE4)).2
    apply mul_right_cancel₀ hE2
    linear_combination hthree
  have hroot : (q^((1:ℝ)/4))^2=Real.sqrt q := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq21 _ _ hq2]
    change (2*q^((1:ℝ)/4)*e21 (q^2)*qPochR (-(q^2)) (q^2)^2)^2=_
    rw [hw]
    simp only [mul_pow,div_pow,hroot]
    field_simp [hE2] <;> ring
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq21 _ _ hq2]
    change (e21 (q^2)*qPochR (-q) (q^2)^2)^2=_
    rw [hu]
    field_simp [hE1,hE4] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq21 _ _ hq2]
    change (e21 (q^2)*qPochR q (q^2)^2)^2=_
    rw [hv]
    field_simp [hE2] <;> ring

/-- Degree-three theta identity with the scale of the two theta triples
retained.  Unlike the homogeneous equation of Entry 17.3.10, this
identity determines the multiplier itself. -/
private lemma thetaMultiplier21 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    thetaThree q^2*(thetaTwo q^2*thetaFour q^2+
      thetaTwo (q^3)^2*thetaFour (q^3)^2) =
    thetaThree (q^3)^2*(thetaTwo (q^3)^2*thetaFour q^2+
      thetaFour (q^3)^2*thetaTwo q^2) := by
  let a := e21 q
  let b := e21 (q^2)
  let c := e21 (q^3)
  let d := e21 (q^4)
  let e := e21 (q^6)
  let f := e21 (q^12)
  let s := Real.sqrt q
  let x := thetaTwo q^2
  let y := thetaFour q^2
  let z := thetaThree q^2
  let X := thetaTwo (q^3)^2
  let Y := thetaFour (q^3)^2
  let Z := thetaThree (q^3)^2
  have ha : a≠0 := by
    simpa only [a,pow_one] using e_ne21 q h0 h1 1 (by decide)
  have hb : b≠0 := e_ne21 q h0 h1 2 (by decide)
  have hc : c≠0 := e_ne21 q h0 h1 3 (by decide)
  have hd : d≠0 := e_ne21 q h0 h1 4 (by decide)
  have he : e≠0 := e_ne21 q h0 h1 6 (by decide)
  have hf : f≠0 := e_ne21 q h0 h1 12 (by decide)
  have hs : s^2=q := Real.sq_sqrt h0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg q
  have hsc : Real.sqrt (q^3)=s^3 := by
    have hs6 : (s^3)^2=q^3 := by rw [← hs]; ring
    rw [← hs6,Real.sqrt_sq (pow_nonneg hs0 3)]
  obtain ⟨htwo,hthree,hfour⟩ := thetaSquares21 q h0 h1
  obtain ⟨hTwo,hThree,hFour⟩ := thetaSquares21 (q^3)
    (pow_pos h0 3) (pow_lt_one₀ h0.le h1 (by decide))
  rw [hsc,show (q^3)^2=q^6 by ring,show (q^3)^4=q^12 by ring] at hTwo
  rw [show (q^3)^2=q^6 by ring,show (q^3)^4=q^12 by ring] at hThree
  rw [show (q^3)^2=q^6 by ring] at hFour
  have hx : x=4*s*d^4/b^2 := htwo
  have hy : y=a^4/b^2 := hfour
  have hz : z=b^10/(a^4*d^4) := hthree
  have hX : X=4*s^3*f^4/e^2 := hTwo
  have hY : Y=c^4/e^2 := hFour
  have hZ : Z=e^10/(c^4*f^4) := hThree
  let H := a^4*b^4*c^4*e^8*f^4
  have hH : H≠0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ha)
      (pow_ne_zero 4 hb)) (pow_ne_zero 4 hc)) (pow_ne_zero 8 he))
    (pow_ne_zero 4 hf)
  have hrow0 : x*z*x*y*H=16*(q*a^4*b^8*c^4*d^4*e^8*f^4) := by
    rw [hx,hy,hz]
    dsimp only [H]
    rw [← hs]
    field_simp [ha,hb,hd] <;> ring
  have hrow1 : x*z*X*Y*H=16*(q^2*b^12*c^8*e^4*f^8) := by
    rw [hx,hz,hX,hY]
    dsimp only [H]
    rw [← hs]
    field_simp [ha,hb,hd,he] <;> ring
  have hrow2 : x*Z*X*y*H=16*(q^2*a^8*d^4*e^16*f^4) := by
    rw [hx,hZ,hX,hy]
    dsimp only [H]
    rw [← hs]
    field_simp [hb,hc,he,hf] <;> ring
  have hrow3 : x*Z*Y*x*H=16*(q*a^4*c^4*d^8*e^16) := by
    rw [hx,hZ,hY]
    dsimp only [H]
    rw [← hs]
    field_simp [hb,hc,he,hf] <;> ring
  have h := RNotes.PartI.Chapter17.Entry17321Modular.degree3_euler q h0 h1
  change q^1*a^4*b^8*c^4*d^4*e^8*f^4+q^2*b^12*c^8*e^4*f^8-
    q^2*a^8*d^4*e^16*f^4-q^1*a^4*c^4*d^8*e^16=0 at h
  simp only [pow_one] at h
  have hh : (x*H)*(z*(x*y+X*Y)-Z*(X*y+Y*x))=0 := by
    linear_combination hrow0+hrow1-hrow2-hrow3+16*h
  have hx0 : x≠0 := (pow_pos (theta_constants_pos q h0 h1).1 2).ne'
  change z*(x*y+X*Y)=Z*(X*y+Y*x)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hx0 hH))

private lemma K_bridge21 (a : ℝ) (ha : 0≤a) :
    ch17K a=completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome21 (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*(ch17K (1-a)/ch17K a))

private lemma uniform21 (a : ℝ) (ha0 : 0<a) (ha1 : a<1) :
    0<nome21 a ∧ nome21 a<1 ∧
    Real.sqrt a=thetaModulus (nome21 a) ∧
    Real.sqrt (1-a)=thetaComplement (nome21 a) ∧
    ch17K a=Real.pi/2*thetaThree (nome21 a)^2 := by
  have hk0 : 0<Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a)=nome21 a := by
    unfold ellipticNome ratioNome nome21
    rw [hc,← K_bridge21 (1-a) (sub_nonneg.mpr ha1.le),← K_bridge21 a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,(K_bridge21 a ha0.le).trans hK⟩

private lemma finish21 (x y z X Y Z : ℝ)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (hZ : Z≠0)
    (h : z*(x*y+X*Y)=Z*(X*y+Y*x)) :
    (z/Z)^2=(X/Z)/(x/z)+(Y/Z)/(y/z)-
      ((X/Z)*(Y/Z))/((x/z)*(y/z)) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hZ) hx) hy)
  calc
    _ = z^2*x*y := by field_simp [hZ] <;> ring
    _ = X*z*Z*y+Y*z*Z*x-X*Y*z^2 := by linear_combination z*h
    _ = _ := by field_simp [hx,hy,hz,hZ] <;> ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 3 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (m ^ 2) = (((Real.sqrt (b / a)) + (Real.sqrt ((1 - b) / (1 - a)))) - (Real.sqrt ((b * (1 - b)) / (a * (1 - a))))) := by
  let q := nome21 a
  let r := nome21 b
  have hratio : ch17K (1-b)/ch17K b = 3*(ch17K (1-a)/ch17K a) := by
    change (3:ℝ)*ch17K (1-a)/ch17K a=ch17K (1-b)/ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r=q^3 := by
    dsimp only [r,q,nome21]
    rw [hratio,← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0,hq1,hsa,hsca,hKa⟩ := uniform21 a ha0 ha1
  obtain ⟨hr0,hr1,hsb,hscb,hKb⟩ := uniform21 b hb0 hb1
  change 0<q at hq0
  change q<1 at hq1
  change 0<r at hr0
  change r<1 at hr1
  let x := thetaTwo q^2
  let y := thetaFour q^2
  let z := thetaThree q^2
  let X := thetaTwo r^2
  let Y := thetaFour r^2
  let Z := thetaThree r^2
  have hx : x≠0 := (pow_pos (theta_constants_pos q hq0 hq1).1 2).ne'
  have hy : y≠0 := (pow_pos (theta_constants_pos q hq0 hq1).2.2 2).ne'
  have hz : z≠0 := (pow_pos (theta_constants_pos q hq0 hq1).2.1 2).ne'
  have hZ : Z≠0 := (pow_pos (theta_constants_pos r hr0 hr1).2.1 2).ne'
  change Real.sqrt a=x/z at hsa
  change Real.sqrt (1-a)=y/z at hsca
  change Real.sqrt b=X/Z at hsb
  change Real.sqrt (1-b)=Y/Z at hscb
  change ch17K a=Real.pi/2*z at hKa
  change ch17K b=Real.pi/2*Z at hKb
  have hth : z*(x*y+X*Y)=Z*(X*y+Y*x) := by
    dsimp only [z,x,y,X,Y,Z]
    rw [hn]
    exact thetaMultiplier21 q hq0 hq1
  have hm : ch17K a/ch17K b=z/Z := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,hZ] <;> ring
  have hR1 : Real.sqrt (b/a)=(X/Z)/(x/z) := by
    rw [Real.sqrt_div hb0.le,hsb,hsa]
  have hR2 : Real.sqrt ((1-b)/(1-a))=(Y/Z)/(y/z) := by
    rw [Real.sqrt_div (sub_nonneg.mpr hb1.le),hscb,hsca]
  have hR3 : Real.sqrt ((b*(1-b))/(a*(1-a)))=
      ((X/Z)*(Y/Z))/((x/z)*(y/z)) := by
    rw [Real.sqrt_div (mul_nonneg hb0.le (sub_nonneg.mpr hb1.le)),
      Real.sqrt_mul hb0.le,Real.sqrt_mul ha0.le,hsb,hscb,hsa,hsca]
  dsimp only
  rw [hm,hR1,hR2,hR3]
  exact finish21 x y z X Y Z hx hy hz hZ hth
