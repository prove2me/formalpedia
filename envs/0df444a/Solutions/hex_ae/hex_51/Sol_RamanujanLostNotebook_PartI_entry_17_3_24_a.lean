-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_24_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:00:15.659156+00:00
-- url     : https://prove2.me/submissions/f65ea0b7-052d-4f44-8097-050ea2d6b4fb

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_34.hex_54.Def_RNotes_PartI_Chapter17_Degree9Multiplier

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_24_a`

Title: Degree-9 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.24, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17.Degree9Multiplier

noncomputable section

private lemma abs24 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP24 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma E_pos24 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E q :=
  qPochR_pos q q (abs24 q h0 h1) (abs24 q h0 h1)

private lemma odd24 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    qPochR q (q^2) = E q / E (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  apply (eq_div_iff (E_pos24 _ h20 h21).ne').2
  exact (qPochR_self_even_odd q (abs24 q h0 h1)).symm

private lemma thetaEuler24 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2 * q^((1:ℝ)/4) * E (q^4)^2 / E (q^2) ∧
    thetaThree q = E (q^2)^5 / (E q^2 * E (q^4)^2) ∧
    thetaFour q = E q^2 / E (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h2 := abs24 (q^2) h20 h21
  have hf1 := E_pos24 q h0 h1
  have hf2 := E_pos24 (q^2) h20 h21
  have hf4 := E_pos24 (q^4) h40 h41
  have hpow : (q^2)^2 = q^4 := by ring
  have hW : qPochR (-(q^2)) (q^2) = E (q^4) / E (q^2) := by
    apply (eq_div_iff hf2.ne').2
    rw [← hpow]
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
  have hU : qPochR (-q) (q^2) = E (q^2)^2 / (E q * E (q^4)) := by
    rw [odd24 q h0 h1, odd24 (q^2) h20 h21, hpow] at hUV
    apply (eq_div_iff (mul_ne_zero hf1.ne' hf4.ne')).2
    field_simp [hf2.ne', hf4.ne'] at hUV
    linear_combination hUV
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1, realP24 (q^2) (q^2) h2,
      realP24 (-(q^2)) (q^2) h2, hW]
    change 2*q^((1:ℝ)/4)*E (q^2)*(E (q^4)/E (q^2))^2=_
    field_simp [hf2.ne'] <;> ring
  · rw [thetaThree_product q h0 h1, realP24 (q^2) (q^2) h2,
      realP24 (-q) (q^2) h2, hU]
    change E (q^2)*(E (q^2)^2/(E q*E (q^4)))^2=_
    field_simp [hf1.ne', hf4.ne'] <;> ring
  · rw [thetaFour_product q h0 h1, realP24 (q^2) (q^2) h2,
      realP24 q (q^2) h2, odd24 q h0 h1]
    change E (q^2)*(E q/E (q^2))^2=_
    field_simp [hf2.ne'] <;> ring

private lemma pos_sq_eq24 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u^2=v^2) : u=v := by
  have hf : (u-v)*(u+v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos hu hv).ne')

private lemma theta_ratio24 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    let x := Real.sqrt (thetaTwo (q^9)/thetaTwo q)
    let y := Real.sqrt (thetaFour (q^9)/thetaFour q)
    let z := Real.sqrt (thetaThree (q^9)/thetaThree q)
    x*z+y*z-x*y=1 := by
  let a := E q
  let b := E (q^2)
  let c := E (q^9)
  let d := E (q^4)
  let e := E (q^18)
  let f := E (q^36)
  let x := Real.sqrt (thetaTwo (q^9)/thetaTwo q)
  let y := Real.sqrt (thetaFour (q^9)/thetaFour q)
  let z := Real.sqrt (thetaThree (q^9)/thetaThree q)
  change x*z+y*z-x*y=1
  have hpow (n : ℕ) (hn : n≠0) : 0<E (q^n) :=
    E_pos24 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have ha : 0<a := E_pos24 q h0 h1
  have hb : 0<b := hpow 2 (by decide)
  have hc : 0<c := hpow 9 (by decide)
  have hd : 0<d := hpow 4 (by decide)
  have he : 0<e := hpow 18 (by decide)
  have hf : 0<f := hpow 36 (by decide)
  have h90 : 0<q^9 := pow_pos h0 _
  have h91 : q^9<1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨h92,h93,h94⟩ := theta_constants_pos (q^9) h90 h91
  have hx : 0<x := Real.sqrt_pos.2 (div_pos h92 h2)
  have hy : 0<y := Real.sqrt_pos.2 (div_pos h94 h4)
  have hz : 0<z := Real.sqrt_pos.2 (div_pos h93 h3)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler24 q h0 h1
  obtain ⟨ht92,ht93,ht94⟩ := thetaEuler24 (q^9) h90 h91
  have hscale : (q^9)^((1:ℝ)/4)=q^2*q^((1:ℝ)/4) := by
    calc
      _ = q^(((9:ℕ):ℝ)*(1/4:ℝ)) :=
        (Real.rpow_natCast_mul h0.le 9 (1/4)).symm
      _ = q^(((2:ℕ):ℝ)+(1/4:ℝ)) := by congr 1 <;> norm_num
      _ = _ := by rw [Real.rpow_add h0,Real.rpow_natCast]
  rw [hscale,show (q^9)^2=q^18 by ring,show (q^9)^4=q^36 by ring] at ht92
  rw [show (q^9)^2=q^18 by ring,show (q^9)^4=q^36 by ring] at ht93
  rw [show (q^9)^2=q^18 by ring] at ht94
  have ht2' : thetaTwo q=2*q^((1:ℝ)/4)*d^2/b := ht2
  have ht3' : thetaThree q=b^5/(a^2*d^2) := ht3
  have ht4' : thetaFour q=a^2/b := ht4
  have ht92' : thetaTwo (q^9)=2*(q^2*q^((1:ℝ)/4))*f^2/e := ht92
  have ht93' : thetaThree (q^9)=e^5/(c^2*f^2) := ht93
  have ht94' : thetaFour (q^9)=c^2/e := ht94
  have hx2 : x^2=q^2*f^2*b/(d^2*e) := by
    change (Real.sqrt (thetaTwo (q^9)/thetaTwo q))^2=_
    rw [Real.sq_sqrt (div_pos h92 h2).le,ht92',ht2']
    field_simp [hb.ne',hd.ne',he.ne',(Real.rpow_pos_of_pos h0 (1/4:ℝ)).ne'] <;> ring
  have hy2 : y^2=c^2*b/(a^2*e) := by
    change (Real.sqrt (thetaFour (q^9)/thetaFour q))^2=_
    rw [Real.sq_sqrt (div_pos h94 h4).le,ht94',ht4']
    field_simp [ha.ne',hb.ne',he.ne'] <;> ring
  have hz2 : z^2=e^5*a^2*d^2/(b^5*c^2*f^2) := by
    change (Real.sqrt (thetaThree (q^9)/thetaThree q))^2=_
    rw [Real.sq_sqrt (div_pos h93 h3).le,ht93',ht3']
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',hf.ne'] <;> ring
  have hxz : x*z=q*a*e^2/(c*b^2) := by
    apply pos_sq_eq24 (mul_pos hx hz) (by positivity)
    rw [mul_pow,hx2,hz2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hyz : y*z=d*e^2/(f*b^2) := by
    apply pos_sq_eq24 (mul_pos hy hz) (by positivity)
    rw [mul_pow,hy2,hz2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have hxy : x*y=q*c*f*b/(a*d*e) := by
    apply pos_sq_eq24 (mul_pos hx hy) (by positivity)
    rw [mul_pow,hx2,hy2]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne',hf.ne'] <;> ring
  have h := degree9_cleared q h0 h1
  change q*a^2*d*f*e^3+a*c*d^2*e^3-q*c^2*f^2*b^3-a*d*c*f*b^2*e=0 at h
  let H := a*d*c*f*b^2*e
  have hH : H≠0 := by dsimp only [H]; positivity
  have hA : (x*z)*H=q*a^2*d*f*e^3 := by
    rw [hxz]
    dsimp only [H]
    field_simp [hc.ne',hb.ne'] <;> ring
  have hB : (y*z)*H=a*c*d^2*e^3 := by
    rw [hyz]
    dsimp only [H]
    field_simp [hf.ne',hb.ne'] <;> ring
  have hC : (x*y)*H=q*c^2*f^2*b^3 := by
    rw [hxy]
    dsimp only [H]
    field_simp [ha.ne',hd.ne',he.ne'] <;> ring
  apply mul_right_cancel₀ hH
  rw [sub_mul,add_mul,one_mul,hA,hB,hC]
  exact sub_eq_zero.mp h

private lemma Kbridge24 (x : ℝ) (hx : 0 ≤ x) :
    ch17K x = completeEllipticK (Real.sqrt x) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt hx]

private noncomputable def nome24 (x : ℝ) : ℝ :=
  Real.exp (-Real.pi * (ch17K (1-x)/ch17K x))

private lemma uniform24 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome24 x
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
  have hn : ellipticNome (Real.sqrt x) = nome24 x := by
    unfold ellipticNome ratioNome nome24
    rw [hc, ← Kbridge24 (1-x) (by linarith), ← Kbridge24 x hx0.le]
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hm,hc',hK⟩ := h
  let q := nome24 x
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
  · rw [Kbridge24 x hx0.le]
    exact hK

private lemma eighth24 (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^8) (1/8 : ℝ) = x := by
  have hp := (Real.rpow_natCast_mul hx 8 ((1:ℝ)/8)).symm
  rw [show ((8:ℕ):ℝ)*((1:ℝ)/8)=1 by norm_num, Real.rpow_one] at hp
  exact hp

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17.Degree9Multiplier
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 9 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (Real.sqrt m) = (((Real.rpow (b / a) (1 / 8 : ℝ)) + (Real.rpow ((1 - b) / (1 - a)) (1 / 8 : ℝ))) - (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 8 : ℝ))) := by
  let q := nome24 a
  let r := nome24 b
  obtain ⟨hq0,hq1,ha,hac,hKa⟩ := uniform24 a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,hKb⟩ := uniform24 b hb0 hb1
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
  have hd : 9*(ch17K (1-a)/ch17K a) = ch17K (1-b)/ch17K b := by
    simpa [ch17Degree, mul_div_assoc] using hdegree
  have hn : r = q^9 := by
    change nome24 b = nome24 a^9
    unfold nome24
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
  have hth : x*z+y*z-x*y=1 := by
    dsimp only [x,y,z]
    rw [hn]
    exact theta_ratio24 q hq0 hq1
  have hrat1 : b/a=(x/z)^8 := by
    calc
      b/a = ((thetaTwo r/thetaTwo q)/(thetaThree r/thetaThree q))^4 := by
        rw [hb,ha]
        field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
      _ = ((x/z)^2)^4 := by
        have he : (x/z)^2 = (thetaTwo r/thetaTwo q)/(thetaThree r/thetaThree q) := by
          rw [div_pow,hx2,hz2]
        exact congrArg (fun u : ℝ => u^4) he.symm
      _ = _ := by ring
  have hrat2 : (1-b)/(1-a)=(y/z)^8 := by
    calc
      (1-b)/(1-a) = ((thetaFour r/thetaFour q)/(thetaThree r/thetaThree q))^4 := by
        rw [hbc,hac]
        field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
      _ = ((y/z)^2)^4 := by
        have he : (y/z)^2 = (thetaFour r/thetaFour q)/(thetaThree r/thetaThree q) := by
          rw [div_pow,hy2,hz2]
        exact congrArg (fun u : ℝ => u^4) he.symm
      _ = _ := by ring
  have hrat3 : (b*(1-b))/(a*(1-a))=((x/z)*(y/z))^8 := by
    calc
      _ = (b/a)*((1-b)/(1-a)) := by
        field_simp [ha0.ne',(sub_pos.mpr ha1).ne'] <;> ring
      _ = _ := by rw [hrat1,hrat2,mul_pow]
  have hm : Real.sqrt (ch17K a/ch17K b)=1/z^2 := by
    have hK : ch17K a/ch17K b=(thetaThree q/thetaThree r)^2 := by
      rw [hKa,hKb]
      field_simp [hr3.ne',Real.pi_ne_zero] <;> ring
    rw [hK,Real.sqrt_sq (div_pos hq3 hr3).le,hz2]
    field_simp [hq3.ne',hr3.ne'] <;> ring
  dsimp only
  rw [hm,hrat1,hrat2,hrat3,
    eighth24 _ (div_pos hx hz).le,
    eighth24 _ (div_pos hy hz).le,
    eighth24 _ (mul_pos (div_pos hx hz) (div_pos hy hz)).le]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz.ne')
  calc
    _ = 1 := by field_simp [hz.ne']
    _ = x*z+y*z-x*y := hth.symm
    _ = _ := by field_simp [hz.ne'] <;> ring
