-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_26_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:16.131385+00:00
-- url     : https://prove2.me/submissions/3db9d331-1e64-42b4-9c80-36db33e350eb

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_da.hex_42.Def_RNotes_PartI_Chapter17_Degree17InverseMultiplier
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_26_b`

Title: Degree-17 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.26, p. 392.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

noncomputable section

private abbrev e17 (q : ℝ) : ℝ := qPochR q q

private lemma realPoch_eq17 (a q : ℝ) (hq : |q|<1) :
    realQPoch a q=qPochR a q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma e_ne17 (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (n : ℕ) (hn : n≠0) : e17 (q^n) ≠ 0 :=
  RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 n hn

/-- The theta constants in terms of the Euler products. -/
private lemma thetaEuler17 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    thetaTwo q = 2*q^((1:ℝ)/4)*(e17 (q^4))^2/e17 (q^2) ∧
    thetaThree q = (e17 (q^2))^5/((e17 q)^2*(e17 (q^4))^2) ∧
    thetaFour q = (e17 q)^2/e17 (q^2) := by
  have hq : |q|<1 := by simpa [abs_of_pos h0] using h1
  have hq2 : |q^2|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hE1 : e17 q≠0 := by
    simpa only [pow_one] using e_ne17 q h0 h1 1 (by decide)
  have hE2 := e_ne17 q h0 h1 2 (by decide)
  have hE4 := e_ne17 q h0 h1 4 (by decide)
  have hodd := qPochR_self_even_odd q hq
  change e17 q=qPochR q (q^2)*e17 (q^2) at hodd
  have hv : qPochR q (q^2)=e17 q/e17 (q^2) :=
    (eq_div_iff hE2).2 hodd.symm
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  change e17 (-q)=qPochR (-q) (q^2)*e17 (q^2) at hn
  have hw0 := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2=q^4 by ring] at hw0
  have hw1 : e17 (q^4)=qPochR (-(q^2)) (q^2)*e17 (q^2) := hw0.symm
  have hw : qPochR (-(q^2)) (q^2)=e17 (q^4)/e17 (q^2) :=
    (eq_div_iff hE2).2 hw1.symm
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change e17 (-q)*e17 q*e17 (q^4)=e17 (q^2)^3 at hthree
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2)=e17 (q^2)^2/(e17 q*e17 (q^4)) := by
    apply (eq_div_iff (mul_ne_zero hE1 hE4)).2
    apply mul_right_cancel₀ hE2
    linear_combination hthree
  refine ⟨?_,?_,?_⟩
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq17 _ _ hq2]
    change 2*q^((1:ℝ)/4)*e17 (q^2)*qPochR (-(q^2)) (q^2)^2=_
    rw [hw]
    field_simp [hE2] <;> ring
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq17 _ _ hq2]
    change e17 (q^2)*qPochR (-q) (q^2)^2=_
    rw [hu]
    field_simp [hE1,hE4] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq17 _ _ hq2]
    change e17 (q^2)*qPochR q (q^2)^2=_
    rw [hv]
    field_simp [hE2] <;> ring

private lemma pos_sq_eq17 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u^2=v^2) : u=v := by
  have hf : (u-v)*(u+v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos hu hv).ne')

private lemma theta_inverse17 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := Real.sqrt (thetaTwo q/thetaTwo (q^17))
    let y := Real.sqrt (thetaFour q/thetaFour (q^17))
    let z := Real.sqrt (thetaThree q/thetaThree (q^17))
    (x*z)^2+(y*z)^2+(x*y)^2-2*(x*z)*(y*z)-2*(x*z)*(x*y)-2*(y*z)*(x*y)=17 := by
  let a := e17 q
  let b := e17 (q^2)
  let c := e17 (q^17)
  let d := e17 (q^4)
  let e := e17 (q^34)
  let f := e17 (q^68)
  let x := Real.sqrt (thetaTwo q/thetaTwo (q^17))
  let y := Real.sqrt (thetaFour q/thetaFour (q^17))
  let z := Real.sqrt (thetaThree q/thetaThree (q^17))
  change (x*z)^2+(y*z)^2+(x*y)^2-2*(x*z)*(y*z)-2*(x*z)*(x*y)-2*(y*z)*(x*y)=17
  have hp (n : ℕ) (hn : n≠0) : 0 < e17 (q^n) := by
    have h := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 n hn
    exact qPochR_pos _ _ h h
  have ha : 0 < a := by simpa only [a,pow_one] using hp 1 (by decide)
  have hb : 0 < b := hp 2 (by decide)
  have hc : 0 < c := hp 17 (by decide)
  have hd : 0 < d := hp 4 (by decide)
  have he : 0 < e := hp 34 (by decide)
  have hf : 0 < f := hp 68 (by decide)
  have h170 : 0 < q^17 := pow_pos h0 _
  have h171 : q^17 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨h172,h173,h174⟩ := theta_constants_pos (q^17) h170 h171
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos h2 h172)
  have hy : 0 < y := Real.sqrt_pos.2 (div_pos h4 h174)
  have hz : 0 < z := Real.sqrt_pos.2 (div_pos h3 h173)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler17 q h0 h1
  obtain ⟨ht172,ht173,ht174⟩ := thetaEuler17 (q^17) h170 h171
  have hscale : (q^17)^((1:ℝ)/4)=q^4*q^((1:ℝ)/4) := by
    calc
      _ = q^(((17:ℕ):ℝ)*(1/4:ℝ)) :=
        (Real.rpow_natCast_mul h0.le 17 (1/4)).symm
      _ = q^(((4:ℕ):ℝ)+(1/4:ℝ)) := by congr 1 <;> norm_num
      _ = _ := by rw [Real.rpow_add h0,Real.rpow_natCast]
  rw [hscale,show (q^17)^2=q^34 by ring,show (q^17)^4=q^68 by ring] at ht172
  rw [show (q^17)^2=q^34 by ring,show (q^17)^4=q^68 by ring] at ht173
  rw [show (q^17)^2=q^34 by ring] at ht174
  have ht2' : thetaTwo q=2*q^((1:ℝ)/4)*d^2/b := ht2
  have ht3' : thetaThree q=b^5/(a^2*d^2) := ht3
  have ht4' : thetaFour q=a^2/b := ht4
  have ht172' : thetaTwo (q^17)=2*(q^4*q^((1:ℝ)/4))*f^2/e := ht172
  have ht173' : thetaThree (q^17)=e^5/(c^2*f^2) := ht173
  have ht174' : thetaFour (q^17)=c^2/e := ht174
  have hx2 : x^2=d^2*e/(q^4*f^2*b) := by
    change (Real.sqrt (thetaTwo q/thetaTwo (q^17)))^2=_
    rw [Real.sq_sqrt (div_pos h2 h172).le,ht2',ht172']
    field_simp [h0.ne',hb.ne',he.ne',hf.ne',(Real.rpow_pos_of_pos h0 (1/4:ℝ)).ne'] <;> ring
  have hy2 : y^2=a^2*e/(b*c^2) := by
    change (Real.sqrt (thetaFour q/thetaFour (q^17)))^2=_
    rw [Real.sq_sqrt (div_pos h4 h174).le,ht4',ht174']
    field_simp [hb.ne',hc.ne',he.ne'] <;> ring
  have hz2 : z^2=b^5*c^2*f^2/(e^5*a^2*d^2) := by
    change (Real.sqrt (thetaThree q/thetaThree (q^17)))^2=_
    rw [Real.sq_sqrt (div_pos h3 h173).le,ht3',ht173']
    field_simp [ha.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hxz : x*z=c*b^2/(q^2*a*e^2) := by
    apply pos_sq_eq17 (mul_pos hx hz) (by positivity)
    rw [mul_pow,hx2,hz2]
    field_simp [h0.ne',ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hyz : y*z=f*b^2/(d*e^2) := by
    apply pos_sq_eq17 (mul_pos hy hz) (by positivity)
    rw [mul_pow,hy2,hz2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hxy : x*y=a*d*e/(q^2*c*f*b) := by
    apply pos_sq_eq17 (mul_pos hx hy) (by positivity)
    rw [mul_pow,hx2,hy2]
    field_simp [h0.ne',ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  let L := q^2*a*d*c*f*b*e^2
  have hL : L ≠ 0 := by dsimp only [L]; positivity
  have hu : (x*z)*L=c^2*d*f*b^3 := by
    rw [hxz]
    dsimp only [L]
    field_simp [h0.ne',ha.ne',he.ne'] <;> ring
  have hv : (y*z)*L=q^2*a*c*f^2*b^3 := by
    rw [hyz]
    dsimp only [L]
    field_simp [hd.ne',he.ne'] <;> ring
  have hw : (x*y)*L=a^2*d^2*e^3 := by
    rw [hxy]
    dsimp only [L]
    field_simp [h0.ne',hc.ne',hf.ne',hb.ne'] <;> ring
  have h := RNotes.PartI.Chapter17.Degree17InverseMultiplier.degree17_cleared q h0 h1
  change (c^2*d*f*b^3)^2+(q^2*a*c*f^2*b^3)^2+(a^2*d^2*e^3)^2-
    2*(c^2*d*f*b^3)*(q^2*a*c*f^2*b^3)-
    2*(c^2*d*f*b^3)*(a^2*d^2*e^3)-
    2*(q^2*a*c*f^2*b^3)*(a^2*d^2*e^3)=17*L^2 at h
  rw [← hu,← hv,← hw] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hL)
  linear_combination h

private lemma K_bridge17 (a : ℝ) (ha : 0≤a) :
    ch17K a=completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome17 (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*(ch17K (1-a)/ch17K a))

private lemma uniform17 (a : ℝ) (ha0 : 0<a) (ha1 : a<1) :
    0<nome17 a ∧ nome17 a<1 ∧
    Real.sqrt a=thetaModulus (nome17 a) ∧
    Real.sqrt (1-a)=thetaComplement (nome17 a) ∧
    ch17K a=Real.pi/2*thetaThree (nome17 a)^2 := by
  have hk0 : 0<Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a)=nome17 a := by
    unfold ellipticNome ratioNome nome17
    rw [hc,← K_bridge17 (1-a) (sub_nonneg.mpr ha1.le),← K_bridge17 a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,(K_bridge17 a ha0.le).trans hK⟩

private lemma fourth_from_sqrt17 {t u v : ℝ} (ht : 0 ≤ t) (hv : v ≠ 0)
    (h : Real.sqrt t=u^2/v^2) : t=(u/v)^4 := by
  calc
    t = (Real.sqrt t)^2 := (Real.sq_sqrt ht).symm
    _ = (u^2/v^2)^2 := by rw [h]
    _ = _ := by field_simp [hv] <;> ring

private lemma eighth17 (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^8) (1/8 : ℝ) = x := by
  have hp := (Real.rpow_natCast_mul hx 8 ((1:ℝ)/8)).symm
  rw [show ((8:ℕ):ℝ)*((1:ℝ)/8)=1 by norm_num, Real.rpow_one] at hp
  exact hp

private lemma fourth17 (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^8) (1/4 : ℝ) = x^2 := by
  have hp := (Real.rpow_natCast_mul hx 8 ((1:ℝ)/4)).symm
  rw [show ((8:ℕ):ℝ)*((1:ℝ)/4)=((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
  exact hp

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 17 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (17 / m) = ((((Real.rpow (a / b) (1 / 4 : ℝ)) + (Real.rpow ((1 - a) / (1 - b)) (1 / 4 : ℝ))) + (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 4 : ℝ))) - ((2 * (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 8 : ℝ))) * ((1 + (Real.rpow (a / b) (1 / 8 : ℝ))) + (Real.rpow ((1 - a) / (1 - b)) (1 / 8 : ℝ))))) := by
  let q := nome17 a
  let r := nome17 b
  have hd : ch17K (1-b)/ch17K b = 17*(ch17K (1-a)/ch17K a) := by
    change (17:ℝ)*ch17K (1-a)/ch17K a=ch17K (1-b)/ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r=q^17 := by
    dsimp only [r,q,nome17]
    rw [hd,← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0,hq1,hsa,hsca,hKa⟩ := uniform17 a ha0 ha1
  obtain ⟨hr0,hr1,hsb,hscb,hKb⟩ := uniform17 b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos r hr0 hr1
  change Real.sqrt a=thetaTwo q^2/thetaThree q^2 at hsa
  change Real.sqrt (1-a)=thetaFour q^2/thetaThree q^2 at hsca
  change Real.sqrt b=thetaTwo r^2/thetaThree r^2 at hsb
  change Real.sqrt (1-b)=thetaFour r^2/thetaThree r^2 at hscb
  change ch17K a=Real.pi/2*thetaThree q^2 at hKa
  change ch17K b=Real.pi/2*thetaThree r^2 at hKb
  have ha := fourth_from_sqrt17 ha0.le hq3.ne' hsa
  have hac := fourth_from_sqrt17 (sub_nonneg.mpr ha1.le) hq3.ne' hsca
  have hb := fourth_from_sqrt17 hb0.le hr3.ne' hsb
  have hbc := fourth_from_sqrt17 (sub_nonneg.mpr hb1.le) hr3.ne' hscb
  let x := Real.sqrt (thetaTwo q/thetaTwo r)
  let y := Real.sqrt (thetaFour q/thetaFour r)
  let z := Real.sqrt (thetaThree q/thetaThree r)
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos hq2 hr2)
  have hy : 0 < y := Real.sqrt_pos.2 (div_pos hq4 hr4)
  have hz : 0 < z := Real.sqrt_pos.2 (div_pos hq3 hr3)
  have hx2 : x^2=thetaTwo q/thetaTwo r := Real.sq_sqrt (div_pos hq2 hr2).le
  have hy2 : y^2=thetaFour q/thetaFour r := Real.sq_sqrt (div_pos hq4 hr4).le
  have hz2 : z^2=thetaThree q/thetaThree r := Real.sq_sqrt (div_pos hq3 hr3).le
  have hth : (x*z)^2+(y*z)^2+(x*y)^2-2*(x*z)*(y*z)-2*(x*z)*(x*y)-2*(y*z)*(x*y)=17 := by
    dsimp only [x,y,z]
    rw [hn]
    exact theta_inverse17 q hq0 hq1
  have hrat1 : a/b=(x/z)^8 := by
    calc
      a/b = ((thetaTwo q/thetaTwo r)/(thetaThree q/thetaThree r))^4 := by
        rw [ha,hb]
        field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
      _ = (x^2/z^2)^4 := by rw [hx2,hz2]
      _ = ((x/z)^2)^4 :=
        congrArg (fun s : ℝ => s^4) (div_pow x z 2).symm
      _ = _ := by ring
  have hrat2 : (1-a)/(1-b)=(y/z)^8 := by
    calc
      (1-a)/(1-b) = ((thetaFour q/thetaFour r)/(thetaThree q/thetaThree r))^4 := by
        rw [hac,hbc]
        field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
      _ = (y^2/z^2)^4 := by rw [hy2,hz2]
      _ = ((y/z)^2)^4 :=
        congrArg (fun s : ℝ => s^4) (div_pow y z 2).symm
      _ = _ := by ring
  have hrat3 : (a*(1-a))/(b*(1-b))=((x/z)*(y/z))^8 := by
    calc
      _ = (a/b)*((1-a)/(1-b)) := by
        field_simp [hb0.ne',(sub_pos.mpr hb1).ne'] <;> ring
      _ = _ := by rw [hrat1,hrat2,mul_pow]
  have hm : ch17K a/ch17K b=z^4 := by
    calc
      _ = (thetaThree q/thetaThree r)^2 := by
        rw [hKa,hKb]
        field_simp [hr3.ne',Real.pi_ne_zero] <;> ring
      _ = (z^2)^2 := by rw [hz2]
      _ = _ := by ring
  dsimp only
  rw [hm,hrat1,hrat2,hrat3,
    fourth17 _ (div_pos hx hz).le,
    fourth17 _ (div_pos hy hz).le,
    fourth17 _ (mul_pos (div_pos hx hz) (div_pos hy hz)).le,
    eighth17 _ (div_pos hx hz).le,
    eighth17 _ (div_pos hy hz).le,
    eighth17 _ (mul_pos (div_pos hx hz) (div_pos hy hz)).le]
  apply mul_right_cancel₀ (pow_ne_zero 4 hz.ne')
  calc
    _ = 17 := by field_simp [hz.ne']
    _ = (x*z)^2+(y*z)^2+(x*y)^2-2*(x*z)*(y*z)-2*(x*z)*(x*y)-2*(y*z)*(x*y) := hth.symm
    _ = _ := by field_simp [hz.ne'] <;> ring
