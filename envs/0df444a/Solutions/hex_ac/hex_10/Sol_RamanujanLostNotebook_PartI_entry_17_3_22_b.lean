-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_22_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:17:50.698393+00:00
-- url     : https://prove2.me/submissions/b274347a-44b4-490c-b43e-05a02d5985c7

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_6c.hex_29.Def_RNotes_PartI_Chapter17_Entry_17_2_1
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_22_b`

Title: Degree-5 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.22, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f rp set1u set1v domain e17201)

private lemma abs22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP22b (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma f_eq22b (q : ℝ) (hq : |q| < 1) :
    f q = qPochR q q := realP22b q q hq

private lemma f_pos22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < f q := by
  rw [f_eq22b q (abs22b q h0 h1)]
  exact qPochR_pos q q (abs22b q h0 h1) (abs22b q h0 h1)

private lemma odd22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    qPochR q (q^2) = f q / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  apply (eq_div_iff (f_pos22b _ h20 h21).ne').2
  rw [f_eq22b q (abs22b q h0 h1), f_eq22b (q^2) (abs22b _ h20 h21)]
  exact (qPochR_self_even_odd q (abs22b q h0 h1)).symm

private lemma thetaEuler22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2 * q^((1:ℝ)/4) * f (q^4)^2 / f (q^2) ∧
    thetaThree q = f (q^2)^5 / (f q^2 * f (q^4)^2) ∧
    thetaFour q = f q^2 / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h2 := abs22b (q^2) h20 h21
  have h4 := abs22b (q^4) h40 h41
  have hf1 := f_pos22b q h0 h1
  have hf2 := f_pos22b (q^2) h20 h21
  have hf4 := f_pos22b (q^4) h40 h41
  have hpow : (q^2)^2 = q^4 := by ring
  have hW : qPochR (-(q^2)) (q^2) = f (q^4) / f (q^2) := by
    apply (eq_div_iff hf2.ne').2
    rw [f_eq22b (q^2) h2, f_eq22b (q^4) h4, ← hpow]
    exact qPochR_neg_mul_self (q^2) h2
  have hUV : qPochR (-q) (q^2) * qPochR q (q^2) =
      qPochR (q^2) ((q^2)^2) := by
    unfold qPochR
    rw [← (qPochR_multipliable (-q) (q^2) h2).tprod_mul
        (qPochR_multipliable q (q^2) h2)]
    apply tprod_congr
    intro n
    rw [show ((q^2)^2)^n = ((q^2)^n)^2 by
      rw [← pow_mul (q^2) 2 n, ← pow_mul (q^2) n 2, Nat.mul_comm 2 n]]
    ring
  have hU : qPochR (-q) (q^2) = f (q^2)^2 / (f q * f (q^4)) := by
    rw [odd22b q h0 h1, odd22b (q^2) h20 h21, hpow] at hUV
    apply (eq_div_iff (mul_ne_zero hf1.ne' hf4.ne')).2
    calc
      _ = (qPochR (-q) (q^2) * (f q / f (q^2))) *
          (f (q^2) * f (q^4)) := by field_simp [hf2.ne'] <;> ring
      _ = _ := by rw [hUV]; field_simp [hf4.ne'] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1, realP22b (q^2) (q^2) h2,
      realP22b (-(q^2)) (q^2) h2, ← f_eq22b (q^2) h2, hW]
    field_simp [hf2.ne'] <;> ring
  · rw [thetaThree_product q h0 h1, realP22b (q^2) (q^2) h2,
      realP22b (-q) (q^2) h2, ← f_eq22b (q^2) h2, hU]
    field_simp [hf1.ne', hf4.ne'] <;> ring
  · rw [thetaFour_product q h0 h1, realP22b (q^2) (q^2) h2,
      realP22b q (q^2) h2, ← f_eq22b (q^2) h2, odd22b q h0 h1]
    field_simp [hf2.ne'] <;> ring

private lemma eta_pos22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < set1u q := by
  unfold set1u rp
  exact div_pos (f_pos22b q h0 h1)
    (mul_pos (Real.rpow_pos_of_pos h0 _)
      (f_pos22b (q^5) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by decide))))

private lemma eta_v22b (q : ℝ) (hq0 : 0 < q) : set1v q 2 = set1u (q^2) := by
  have hr : rp (q^2) (1/6) = rp q (2/6) := by
    change (q ^ (2 : ℕ)) ^ (1/6 : ℝ) = q ^ (2/6 : ℝ)
    calc
      _ = q ^ (((2 : ℕ) : ℝ) * (1/6 : ℝ)) :=
        (Real.rpow_natCast_mul hq0.le 2 (1/6)).symm
      _ = q ^ (2/6 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
  unfold set1v set1u
  rw [hr, show (q^2)^5 = q^(5*2) by ring] <;> norm_num

private lemma eta_poly22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    set1u q^6 + set1u (q^2)^6 =
      set1u q^4 * set1u (q^2)^4 + 5 * set1u q^2 * set1u (q^2)^2 := by
  have h := RNotes.PartI.Chapter17.Entry_17_2_1.entry_17_2_1 q
  unfold e17201 at h
  have hh := h (show domain q from ⟨h0,h1⟩)
  change set1u q * set1v q 2 + 5/(set1u q * set1v q 2) =
    (set1u q / set1v q 2)^3 + (set1v q 2 / set1u q)^3 at hh
  rw [eta_v22b q h0] at hh
  let u := set1u q
  let v := set1u (q^2)
  have hu : 0 < u := eta_pos22b q h0 h1
  have hv : 0 < v := eta_pos22b (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by decide))
  change u*v+5/(u*v) = (u/v)^3+(v/u)^3 at hh
  change u^6+v^6 = u^4*v^4+5*u^2*v^2
  calc
    _ = ((u/v)^3+(v/u)^3)*(u*v)^3 := by
      field_simp [hu.ne', hv.ne'] <;> ring
    _ = (u*v+5/(u*v))*(u*v)^3 := by rw [hh]
    _ = _ := by field_simp [hu.ne', hv.ne'] <;> ring

private lemma scale22b (q : ℝ) (hq : 0 < q) (n k : ℕ) (c : ℝ)
    (h : (n : ℝ)*c = (1/12:ℝ)*(k : ℝ)) :
    (q^n)^c = (q^((1:ℝ)/12))^k := by
  calc
    _ = q^((n : ℝ)*c) := (Real.rpow_natCast_mul hq.le n c).symm
    _ = q^((1/12:ℝ)*(k : ℝ)) := congrArg (fun r : ℝ => q^r) h
    _ = _ := Real.rpow_mul_natCast hq.le (1/12) k

private lemma theta_eta_ratios22b (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q / thetaTwo (q^5) = set1u (q^4)^2 / set1u (q^2) ∧
    thetaFour q / thetaFour (q^5) = set1u q^2 / set1u (q^2) ∧
    thetaThree q / thetaThree (q^5) =
      set1u (q^2)^5 / (set1u q^2 * set1u (q^4)^2) := by
  have hF (n : ℕ) (hn : n ≠ 0) : 0 < f (q^n) :=
    f_pos22b _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have hf1 := f_pos22b q h0 h1
  have hf2 := hF 2 (by decide)
  have hf4 := hF 4 (by decide)
  have hf5 := hF 5 (by decide)
  have hf10 := hF 10 (by decide)
  have hf20 := hF 20 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler22b q h0 h1
  obtain ⟨ht2',ht3',ht4'⟩ := thetaEuler22b (q^5) (pow_pos h0 _)
    (pow_lt_one₀ h0.le h1 (by decide))
  simp only [show (q^5)^2 = q^10 by ring, show (q^5)^4 = q^20 by ring]
    at ht2' ht3' ht4'
  let g := q^((1:ℝ)/12)
  have hg : 0 < g := Real.rpow_pos_of_pos h0 _
  have hg1 : rp q (1/6) = g^2 := by
    change q ^ (1/6 : ℝ) = g^2
    have h := scale22b q h0 1 2 (1/6) (by norm_num)
    rw [pow_one] at h
    exact h
  have hg2 : rp (q^2) (1/6) = g^4 := scale22b q h0 2 4 (1/6) (by norm_num)
  have hg4 : rp (q^4) (1/6) = g^8 := scale22b q h0 4 8 (1/6) (by norm_num)
  have hgq : q^((1:ℝ)/4) = g^3 := by
    simpa only [pow_one, g] using scale22b q h0 1 3 (1/4) (by norm_num)
  have hgq5 : (q^5)^((1:ℝ)/4) = g^15 := scale22b q h0 5 15 (1/4) (by norm_num)
  have hU : set1u q = f q/(g^2*f (q^5)) := by rw [set1u, hg1]
  have hV : set1u (q^2) = f (q^2)/(g^4*f (q^10)) := by
    rw [set1u, hg2, show (q^2)^5 = q^10 by ring]
  have hW : set1u (q^4) = f (q^4)/(g^8*f (q^20)) := by
    rw [set1u, hg4, show (q^4)^5 = q^20 by ring]
  refine ⟨?_,?_,?_⟩
  · rw [ht2,ht2',hgq,hgq5,hV,hW]
    field_simp [hg.ne', hf1.ne', hf2.ne', hf4.ne', hf5.ne', hf10.ne', hf20.ne'] <;> ring
  · rw [ht4,ht4',hU,hV]
    field_simp [hg.ne', hf1.ne', hf2.ne', hf4.ne', hf5.ne', hf10.ne', hf20.ne'] <;> ring
  · rw [ht3,ht3',hU,hV,hW]
    field_simp [hg.ne', hf1.ne', hf2.ne', hf4.ne', hf5.ne', hf10.ne', hf20.ne'] <;> ring

/-- The second symmetric coefficient of the cubic with roots p and s. -/
private lemma cubic22b (p r s : ℝ) (hps : p ≠ s)
    (h1 : p^3+r^3 = p^2*r^2+5*p*r)
    (h2 : r^3+s^3 = r^2*s^2+5*r*s) :
    r^3*(p+s)-(p*s)^2 = 5*r*(p*s) := by
  have hz : (s-p)*(r^3*(p+s)-(p*s)^2-5*r*(p*s)) = 0 := by
    linear_combination s^2*h1 - p^2*h2
  have hsp : s-p ≠ 0 := sub_ne_zero.mpr (fun h => hps h.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hsp)

private lemma Kbridge22b (x : ℝ) (hx : 0 ≤ x) :
    ch17K x = completeEllipticK (Real.sqrt x) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt hx]

private noncomputable def nome22b (x : ℝ) : ℝ :=
  Real.exp (-Real.pi * (ch17K (1-x)/ch17K x))

private lemma uniform22b (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome22b x
    0 < q ∧ q < 1 ∧
      x = (thetaTwo q/thetaThree q)^4 ∧
      1-x = (thetaFour q/thetaThree q)^4 ∧
      ch17K x = Real.pi/2 * thetaThree q^2 := by
  have hk0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le]
  have hn : ellipticNome (Real.sqrt x) = nome22b x := by
    unfold ellipticNome ratioNome nome22b
    rw [hc, ← Kbridge22b (1-x) (by linarith), ← Kbridge22b x hx0.le]
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hm,hc',hK⟩ := h
  let q := nome22b x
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
  · rw [Kbridge22b x hx0.le]
    exact hK

private lemma fourth22b (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^4) (1/4 : ℝ) = x := by
  have hp := (Real.rpow_natCast_mul hx 4 ((1:ℝ)/4)).symm
  rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one] at hp
  exact hp

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f rp set1u set1v domain e17201)
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 5 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (5 / m) = (((Real.rpow (a / b) (1 / 4 : ℝ)) + (Real.rpow ((1 - a) / (1 - b)) (1 / 4 : ℝ))) - (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 4 : ℝ))) := by
  let q := nome22b a
  let r := nome22b b
  obtain ⟨hq0,hq1,ha,hac,hKa⟩ := uniform22b a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,hKb⟩ := uniform22b b hb0 hb1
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
  have hd : 5*(ch17K (1-a)/ch17K a) = ch17K (1-b)/ch17K b := by
    simpa [ch17Degree, mul_div_assoc] using hdegree
  have hn : r = q^5 := by
    change nome22b b = nome22b a^5
    unfold nome22b
    rw [← hd]
    calc
      _ = Real.exp ((-Real.pi * (ch17K (1-a)/ch17K a)) * (5:ℝ)) := by
        congr 1 <;> ring
      _ = _ := by
        rw [Real.exp_mul]
        exact Real.rpow_natCast _ 5
  have hab : a ≠ b := by
    intro he
    have he' : q = r := congrArg nome22b he
    have hlt : q^5 < q := by
      calc
        q^5 = q^4*q := by ring
        _ < 1*q := mul_lt_mul_of_pos_right (pow_lt_one₀ hq0.le hq1 (by decide)) hq0
        _ = q := one_mul _
    rw [hn] at he'
    exact (ne_of_lt hlt) he'.symm
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos r hr0 hr1
  let x := thetaTwo q / thetaTwo r
  let y := thetaFour q / thetaFour r
  let z := thetaThree q / thetaThree r
  have hx0 : 0 < x := div_pos hq2 hr2
  have hy0 : 0 < y := div_pos hq4 hr4
  have hz0 : 0 < z := div_pos hq3 hr3
  have hrat1 : a/b = (x/z)^4 := by
    rw [ha,hb]
    dsimp only [x,z]
    field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
  have hrat2 : (1-a)/(1-b) = (y/z)^4 := by
    rw [hac,hbc]
    dsimp only [y,z]
    field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
  have hrat3 : (a*(1-a))/(b*(1-b)) = ((x/z)*(y/z))^4 := by
    calc
      _ = (a/b)*((1-a)/(1-b)) := by
        field_simp [hb0.ne', (sub_pos.mpr hb1).ne'] <;> ring
      _ = _ := by rw [hrat1,hrat2,mul_pow]
  have hxy : x ≠ y := by
    intro he
    have hrel : a/b = (1-a)/(1-b) := by rw [hrat1,hrat2,he]
    have hclear := (div_eq_div_iff hb0.ne' (sub_pos.mpr hb1).ne').mp hrel
    apply hab
    linear_combination hclear
  have hm : ch17K a/ch17K b = z^2 := by
    rw [hKa,hKb]
    dsimp only [z]
    field_simp [hr3.ne', Real.pi_ne_zero] <;> ring
  let U := set1u q
  let V := set1u (q^2)
  let W := set1u (q^4)
  have hU : 0 < U := eta_pos22b q hq0 hq1
  have hV : 0 < V := eta_pos22b (q^2) (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (by decide))
  have hW : 0 < W := eta_pos22b (q^4) (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (by decide))
  obtain ⟨hx,hy,hz⟩ := theta_eta_ratios22b q hq0 hq1
  have hx' : x = W^2/V := by
    change thetaTwo q / thetaTwo r = _
    rw [hn]
    exact hx
  have hy' : y = U^2/V := by
    change thetaFour q / thetaFour r = _
    rw [hn]
    exact hy
  have hz' : z = V^5/(U^2*W^2) := by
    change thetaThree q / thetaThree r = _
    rw [hn]
    exact hz
  have hsep : U^2 ≠ W^2 := by
    intro he
    apply hxy
    rw [hx',hy',he]
  have hp1 : (U^2)^3+(V^2)^3 = (U^2)^2*(V^2)^2+5*(U^2)*(V^2) := by
    have he := eta_poly22b q hq0 hq1
    change U^6+V^6 = U^4*V^4+5*U^2*V^2 at he
    linear_combination he
  have hp2 : (V^2)^3+(W^2)^3 = (V^2)^2*(W^2)^2+5*(V^2)*(W^2) := by
    have he := eta_poly22b (q^2) (pow_pos hq0 2)
      (pow_lt_one₀ hq0.le hq1 (by decide))
    rw [show (q^2)^2 = q^4 by ring] at he
    change V^6+W^6 = V^4*W^4+5*V^2*W^2 at he
    linear_combination he
  have hcoef := cubic22b (U^2) (V^2) (W^2) hsep hp1 hp2
  have hcoef' : V^6*(U^2+W^2)-(U^2*W^2)^2 = 5*V^2*(U^2*W^2) := by
    linear_combination hcoef
  have hxyz : z*(x+y)-x*y = 5 := by
    rw [hx',hy',hz']
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hV.ne')
      (mul_ne_zero (pow_ne_zero 2 hU.ne') (pow_ne_zero 2 hW.ne')))
    calc
      _ = V^6*(U^2+W^2)-(U^2*W^2)^2 := by
        field_simp [hU.ne',hV.ne',hW.ne'] <;> ring
      _ = 5*V^2*(U^2*W^2) := hcoef'
      _ = _ := by ring
  dsimp only
  rw [hm,hrat1,hrat2,hrat3,
    fourth22b _ (div_pos hx0 hz0).le,
    fourth22b _ (div_pos hy0 hz0).le,
    fourth22b _ (mul_pos (div_pos hx0 hz0) (div_pos hy0 hz0)).le]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz0.ne')
  calc
    (5/z^2)*z^2 = 5 := by field_simp [hz0.ne']
    _ = z*(x+y)-x*y := hxyz.symm
    _ = _ := by field_simp [hz0.ne'] <;> ring
