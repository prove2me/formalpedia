-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_26_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:14.811788+00:00
-- url     : https://prove2.me/submissions/7086419b-d81c-497b-a816-d81cf20f6d14

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_31.hex_61.Def_RNotes_PartI_Chapter17_Degree17Multiplier

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_26_a`

Title: Degree-17 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.26, p. 392.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f)
open RNotes.PartI.Chapter17.Degree17Multiplier

noncomputable section

private lemma abs26 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP26 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma f_eq26 (q : ℝ) (hq : |q| < 1) :
    f q = qPochR q q := realP26 q q hq

private lemma f_pos26 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < f q := by
  rw [f_eq26 q (abs26 q h0 h1)]
  exact qPochR_pos q q (abs26 q h0 h1) (abs26 q h0 h1)

private lemma odd26 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    qPochR q (q^2) = f q / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  apply (eq_div_iff (f_pos26 _ h20 h21).ne').2
  rw [f_eq26 q (abs26 q h0 h1), f_eq26 (q^2) (abs26 _ h20 h21)]
  exact (qPochR_self_even_odd q (abs26 q h0 h1)).symm

private lemma thetaEuler26 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2 * q^((1:ℝ)/4) * f (q^4)^2 / f (q^2) ∧
    thetaThree q = f (q^2)^5 / (f q^2 * f (q^4)^2) ∧
    thetaFour q = f q^2 / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h2 := abs26 (q^2) h20 h21
  have h4 := abs26 (q^4) h40 h41
  have hf1 := f_pos26 q h0 h1
  have hf2 := f_pos26 (q^2) h20 h21
  have hf4 := f_pos26 (q^4) h40 h41
  have hpow : (q^2)^2 = q^4 := by ring
  have hW : qPochR (-(q^2)) (q^2) = f (q^4) / f (q^2) := by
    apply (eq_div_iff hf2.ne').2
    rw [f_eq26 (q^2) h2, f_eq26 (q^4) h4, ← hpow]
    exact qPochR_neg_mul_self (q^2) h2
  have hUV : qPochR (-q) (q^2) * qPochR q (q^2) =
      qPochR (q^2) ((q^2)^2) := by
    rw [qPochR, qPochR, qPochR,
      ← (qPochR_multipliable (-q) (q^2) h2).tprod_mul
        (qPochR_multipliable q (q^2) h2)]
    apply tprod_congr
    intro n
    rw [show ((q^2)^2)^n = ((q^2)^n)^2 by
      rw [← pow_mul (q^2) 2 n, ← pow_mul (q^2) n 2, Nat.mul_comm 2 n]]
    ring
  have hU : qPochR (-q) (q^2) = f (q^2)^2 / (f q * f (q^4)) := by
    rw [odd26 q h0 h1, odd26 (q^2) h20 h21, hpow] at hUV
    apply (eq_div_iff (mul_ne_zero hf1.ne' hf4.ne')).2
    field_simp [hf2.ne', hf4.ne'] at hUV
    linear_combination hUV
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1, realP26 (q^2) (q^2) h2,
      realP26 (-(q^2)) (q^2) h2, ← f_eq26 (q^2) h2, hW]
    field_simp [hf2.ne'] <;> ring
  · rw [thetaThree_product q h0 h1, realP26 (q^2) (q^2) h2,
      realP26 (-q) (q^2) h2, ← f_eq26 (q^2) h2, hU]
    field_simp [hf1.ne', hf4.ne'] <;> ring
  · rw [thetaFour_product q h0 h1, realP26 (q^2) (q^2) h2,
      realP26 q (q^2) h2, ← f_eq26 (q^2) h2, odd26 q h0 h1]
    field_simp [hf2.ne'] <;> ring

private lemma positive_sq26 {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (h : u^2=v^2) : u=v := by
  have he : (u-v)*(u+v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos hu hv).ne')

private lemma theta_ratio26 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    let x := Real.sqrt (thetaTwo (q^17)/thetaTwo q)
    let y := Real.sqrt (thetaFour (q^17)/thetaFour q)
    let z := Real.sqrt (thetaThree (q^17)/thetaThree q)
    (x*z)^2+(y*z)^2+(x*y)^2-
      2*((x*z)*(y*z)+(x*z)*(x*y)+(y*z)*(x*y))=1 := by
  let a := f q
  let b := f (q^2)
  let c := f (q^17)
  let d := f (q^4)
  let e := f (q^34)
  let ff := f (q^68)
  let x := Real.sqrt (thetaTwo (q^17)/thetaTwo q)
  let y := Real.sqrt (thetaFour (q^17)/thetaFour q)
  let z := Real.sqrt (thetaThree (q^17)/thetaThree q)
  change (x*z)^2+(y*z)^2+(x*y)^2-
    2*((x*z)*(y*z)+(x*z)*(x*y)+(y*z)*(x*y))=1
  have hp (n : ℕ) (hn : n≠0) : 0<f (q^n) :=
    f_pos26 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have ha : 0<a := f_pos26 q h0 h1
  have hb : 0<b := hp 2 (by decide)
  have hc : 0<c := hp 17 (by decide)
  have hd : 0<d := hp 4 (by decide)
  have he : 0<e := hp 34 (by decide)
  have hf : 0<ff := hp 68 (by decide)
  have h170 : 0<q^17 := pow_pos h0 _
  have h171 : q^17<1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨h172,h173,h174⟩ := theta_constants_pos (q^17) h170 h171
  have hx : 0<x := Real.sqrt_pos.2 (div_pos h172 h2)
  have hy : 0<y := Real.sqrt_pos.2 (div_pos h174 h4)
  have hz : 0<z := Real.sqrt_pos.2 (div_pos h173 h3)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler26 q h0 h1
  obtain ⟨ht172,ht173,ht174⟩ := thetaEuler26 (q^17) h170 h171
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
  have ht172' : thetaTwo (q^17)=2*(q^4*q^((1:ℝ)/4))*ff^2/e := ht172
  have ht173' : thetaThree (q^17)=e^5/(c^2*ff^2) := ht173
  have ht174' : thetaFour (q^17)=c^2/e := ht174
  have hx2 : x^2=q^4*ff^2*b/(d^2*e) := by
    change (Real.sqrt (thetaTwo (q^17)/thetaTwo q))^2=_
    rw [Real.sq_sqrt (div_pos h172 h2).le,ht172',ht2']
    field_simp [hb.ne',hd.ne',he.ne',(Real.rpow_pos_of_pos h0 (1/4:ℝ)).ne'] <;> ring
  have hy2 : y^2=c^2*b/(a^2*e) := by
    change (Real.sqrt (thetaFour (q^17)/thetaFour q))^2=_
    rw [Real.sq_sqrt (div_pos h174 h4).le,ht174',ht4']
    field_simp [ha.ne',hb.ne',he.ne'] <;> ring
  have hz2 : z^2=e^5*a^2*d^2/(b^5*c^2*ff^2) := by
    change (Real.sqrt (thetaThree (q^17)/thetaThree q))^2=_
    rw [Real.sq_sqrt (div_pos h173 h3).le,ht173',ht3']
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',hf.ne'] <;> ring
  have hxz : x*z=q^2*a*e^2/(c*b^2) := by
    apply positive_sq26 (mul_pos hx hz) (by positivity)
    rw [mul_pow,hx2,hz2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hyz : y*z=d*e^2/(ff*b^2) := by
    apply positive_sq26 (mul_pos hy hz) (by positivity)
    rw [mul_pow,hy2,hz2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hxy : x*y=q^2*c*ff*b/(a*d*e) := by
    apply positive_sq26 (mul_pos hx hy) (by positivity)
    rw [mul_pow,hx2,hy2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  let H := denom q
  have hH_eq : H=a*d*c*ff*b^2*e := rfl
  have hH : 0<H := by rw [hH_eq]; positivity
  have hU : (x*z)*H=numU q := by
    rw [hxz,hH_eq]
    change (q^2*a*e^2/(c*b^2))*(a*d*c*ff*b^2*e)=q^2*a^2*d*ff*e^3
    field_simp [hc.ne',hb.ne'] <;> ring
  have hV : (y*z)*H=numV q := by
    rw [hyz,hH_eq]
    change (d*e^2/(ff*b^2))*(a*d*c*ff*b^2*e)=a*c*d^2*e^3
    field_simp [hf.ne',hb.ne'] <;> ring
  have hW : (x*y)*H=numW q := by
    rw [hxy,hH_eq]
    change (q^2*c*ff*b/(a*d*e))*(a*d*c*ff*b^2*e)=q^2*c^2*ff^2*b^3
    field_simp [ha.ne',hd.ne',he.ne'] <;> ring
  have hpoly := degree17_cleared q h0 h1
  have h' : ((x*z)^2+(y*z)^2+(x*y)^2-
      2*((x*z)*(y*z)+(x*z)*(x*y)+(y*z)*(x*y))-1)*H^2=0 := by
    calc
      _ = ((x*z)*H)^2+((y*z)*H)^2+((x*y)*H)^2-
          2*((x*z)*H)*((y*z)*H)-2*((x*z)*H)*((x*y)*H)-
          2*((y*z)*H)*((x*y)*H)-H^2 := by ring
      _ = 0 := by
        rw [hU,hV,hW]
        exact hpoly
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 hH.ne'))

private lemma Kbridge26 (x : ℝ) (hx : 0 ≤ x) :
    ch17K x = completeEllipticK (Real.sqrt x) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt hx]

private noncomputable def nome26 (x : ℝ) : ℝ :=
  Real.exp (-Real.pi * (ch17K (1-x)/ch17K x))

private lemma uniform26 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome26 x
    0 < q ∧ q < 1 ∧
      x = (thetaTwo q/thetaThree q)^4 ∧
      1-x = (thetaFour q/thetaThree q)^4 ∧
      ch17K x = Real.pi/2 * thetaThree q^2 := by
  have hk0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) =
      Real.sqrt (1-x) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le]
  have hn : ellipticNome (Real.sqrt x) = nome26 x := by
    unfold ellipticNome ratioNome nome26
    rw [hc, ← Kbridge26 (1-x) (by linarith), ← Kbridge26 x hx0.le]
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hm,hc',hK⟩ := h
  let q := nome26 x
  change 0 < q ∧ q < 1 ∧ x = (thetaTwo q/thetaThree q)^4 ∧
    1-x = (thetaFour q/thetaThree q)^4 ∧ ch17K x = Real.pi/2 * thetaThree q^2
  have h3 := (theta_constants_pos q hq0 hq1).2.1
  refine ⟨hq0,hq1,?_,?_,?_⟩
  · calc
      x = (Real.sqrt x)^2 := (Real.sq_sqrt hx0.le).symm
      _ = (thetaModulus q)^2 := by rw [hm]
      _ = _ := by unfold thetaModulus; field_simp [h3.ne'] <;> ring
  · calc
      1-x = (Real.sqrt (1-x))^2 := (Real.sq_sqrt (by linarith)).symm
      _ = (thetaComplement q)^2 := by rw [← hc,hc']
      _ = _ := by unfold thetaComplement; field_simp [h3.ne'] <;> ring
  · rw [Kbridge26 x hx0.le]
    exact hK

private lemma fourth26 (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^4) (1/4 : ℝ) = x := by
  have hp := (Real.rpow_natCast_mul hx 4 ((1:ℝ)/4)).symm
  rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one] at hp
  exact hp

private lemma eighth26 (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^8) (1/8 : ℝ) = x := by
  have hp := (Real.rpow_natCast_mul hx 8 ((1:ℝ)/8)).symm
  rw [show ((8:ℕ):ℝ)*((1:ℝ)/8)=1 by norm_num, Real.rpow_one] at hp
  exact hp

private lemma fourth_of_eighth26 (x : ℝ) :
    Real.rpow (x^8) (1/4 : ℝ) = x^2 := by
  rw [show x^8=(x^2)^4 by ring]
  exact fourth26 _ (sq_nonneg x)

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f)
open RNotes.PartI.Chapter17.Degree17Multiplier
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 17 a b) :
    let m : ℝ := ch17K a / ch17K b;
    m = ((((Real.rpow (b / a) (1 / 4 : ℝ)) + (Real.rpow ((1 - b) / (1 - a)) (1 / 4 : ℝ))) + (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 4 : ℝ))) - ((2 * (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 8 : ℝ))) * ((1 + (Real.rpow (b / a) (1 / 8 : ℝ))) + (Real.rpow ((1 - b) / (1 - a)) (1 / 8 : ℝ))))) := by
  let q := nome26 a
  let r := nome26 b
  obtain ⟨hq0,hq1,ha,hac,hKa⟩ := uniform26 a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,hKb⟩ := uniform26 b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change a = (thetaTwo q/thetaThree q)^4 at ha
  change b = (thetaTwo r/thetaThree r)^4 at hb
  change 1-a = (thetaFour q/thetaThree q)^4 at hac
  change 1-b = (thetaFour r/thetaThree r)^4 at hbc
  change ch17K a = Real.pi/2 * thetaThree q^2 at hKa
  change ch17K b = Real.pi/2 * thetaThree r^2 at hKb
  have hd : 17*(ch17K (1-a)/ch17K a) = ch17K (1-b)/ch17K b := by
    simpa [ch17Degree, mul_div_assoc] using hdegree
  have hn : r = q^17 := by
    change nome26 b = nome26 a^17
    unfold nome26
    rw [← hd, ← Real.exp_nat_mul]
    congr 1 <;> ring
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos r hr0 hr1
  let x := Real.sqrt (thetaTwo r/thetaTwo q)
  let y := Real.sqrt (thetaFour r/thetaFour q)
  let z := Real.sqrt (thetaThree r/thetaThree q)
  have hx : 0<x := Real.sqrt_pos.2 (div_pos hr2 hq2)
  have hy : 0<y := Real.sqrt_pos.2 (div_pos hr4 hq4)
  have hz : 0<z := Real.sqrt_pos.2 (div_pos hr3 hq3)
  have hx2 : x^2=thetaTwo r/thetaTwo q := Real.sq_sqrt (div_pos hr2 hq2).le
  have hy2 : y^2=thetaFour r/thetaFour q := Real.sq_sqrt (div_pos hr4 hq4).le
  have hz2 : z^2=thetaThree r/thetaThree q := Real.sq_sqrt (div_pos hr3 hq3).le
  have hth : (x*z)^2+(y*z)^2+(x*y)^2-
      2*((x*z)*(y*z)+(x*z)*(x*y)+(y*z)*(x*y))=1 := by
    dsimp only [x,y,z]
    rw [hn]
    exact theta_ratio26 q hq0 hq1
  have hrat1 : b/a=(x/z)^8 := by
    calc
      b/a = ((thetaTwo r/thetaTwo q)/(thetaThree r/thetaThree q))^4 := by
        rw [hb,ha]
        field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
      _ = ((x/z)^2)^4 := by rw [div_pow x z 2,hx2,hz2]
      _ = _ := by ring
  have hrat2 : (1-b)/(1-a)=(y/z)^8 := by
    calc
      (1-b)/(1-a) = ((thetaFour r/thetaFour q)/(thetaThree r/thetaThree q))^4 := by
        rw [hbc,hac]
        field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
      _ = ((y/z)^2)^4 := by rw [div_pow y z 2,hy2,hz2]
      _ = _ := by ring
  have hrat3 : (b*(1-b))/(a*(1-a))=((x/z)*(y/z))^8 := by
    calc
      _ = (b/a)*((1-b)/(1-a)) := by
        field_simp [ha0.ne',(sub_pos.mpr ha1).ne'] <;> ring
      _ = _ := by rw [hrat1,hrat2,mul_pow]
  have hm : ch17K a/ch17K b=1/z^4 := by
    have hK : ch17K a/ch17K b=(thetaThree q/thetaThree r)^2 := by
      rw [hKa,hKb]
      field_simp [hr3.ne',Real.pi_ne_zero] <;> ring
    rw [hK,show z^4=(z^2)^2 by ring,hz2]
    field_simp [hq3.ne',hr3.ne'] <;> ring
  dsimp only
  rw [hm,hrat1,hrat2,hrat3,
    fourth_of_eighth26 (x/z),fourth_of_eighth26 (y/z),
    fourth_of_eighth26 ((x/z)*(y/z)),
    eighth26 _ (div_pos hx hz).le,
    eighth26 _ (div_pos hy hz).le,
    eighth26 _ (mul_pos (div_pos hx hz) (div_pos hy hz)).le]
  apply mul_right_cancel₀ (pow_ne_zero 4 hz.ne')
  calc
    (1/z^4)*z^4=1 := by field_simp [hz.ne']
    _ = (x*z)^2+(y*z)^2+(x*y)^2-
        2*((x*z)*(y*z)+(x*z)*(x*y)+(y*z)*(x*y)) := hth.symm
    _ = _ := by field_simp [hz.ne'] <;> ring
