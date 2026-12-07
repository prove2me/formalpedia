-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:20:30.825805+00:00
-- url     : https://prove2.me/submissions/a663f78b-a94a-490b-b291-c10f28b68165

import Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
import Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_2_c`

Title: Radical evaluation of the k-parameter.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.17).
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_6_2.part03_of_le` (`k q = rhs17 (t1 q)` for `0 < q ≤ exp(-π√(2/5))`); printed version refuted by `RNotes.PartI.Chapter02.Entry_2_6_2.not_literalStatement`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: domain/branch. The node covers all `0 < q < 1` using the sign `ch02Branch1 q` (`1` for `q ≤ exp(-π√(2/5))`, `-1` beyond); rnote `Entry_2_6_2.part03_of_le` proves only `0 < q ≤ exp(-π√(2/5))` (where the sign is `1`). For `exp(-π√(2/5)) < q < 1` rnote has no theorem (its `not_literalStatement` only refutes the `+` sign there), so that half of the node is NOT covered by rnote.
Difference: platform `ch02K q = ch02RReal q * ch02RReal (q ^ 2) ^ 2` versus rnote `RNotes.PartI.Chapter02.Entry_2_6_2.k q = R q * R (q ^ 2) ^ 2` (same shape; differs only through the definition of R).
Difference: platform `ch02RReal q` is the real part of `q^(1/5) * rrH q / rrG q`; rnote `RNotes.PartI.Chapter02.R q` is the `limUnder` of the approximants `rrApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of `rrG`/`rrH` with rnote `G`/`H` (unchecked).
Difference: node `t = (ch02T1 (Real.log q)).re`, built from complex `thetaChi` and `Complex.exp (log q / 6)`; rnote `RNotes.PartI.Chapter02.Entry_2_5_1.t1 q = q^(1/6) * chi (-q) / chi (-q ^ 5)` with real `chi x = qPochR (-x) (x ^ 2)`. Needs `Complex.exp (log q / 6) = q^(1/6)` and `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: rnote `rhs17 t = 1 / (4 * t ^ 6) * X * Y` with `((√5 ± 1)/2) ^ 6` written out; the node writes `X * Y / (4 * t ^ 6)` with `a ^ 6`, `b ^ 6` and `ch02Branch1 q * √(1 - t^6 a^6)`.
Difference: extra conjuncts `rrG q ≠ 0`, `rrG (q ^ 2) ≠ 0`, `thetaChi (-q ^ 5) ≠ 0`, `4 * t ^ 6 ≠ 0` and three radicands `≥ 0` (positivity: `RNotes.PartI.Chapter02.Entry_2_5_1.t1_pos251`).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter02.Entry_2_6_2 (k P_val Q_val U_val V_val)
open RNotes.PartI.Chapter02.T1RRAlgebra (W Z D sq_unique invsub_injective)
open RNotes.PartI.Chapter02.T1RRRadicals (A B golden_data disc_factor)

open scoped BigOperators

private theorem p262c_poch (w : ℂ) (n : ℕ) :
    qPoch w w n = RNotes.Upstream.finiteQPochhammer w n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer,
        RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ j ∈ Finset.range (n + 1), (1 - w * w ^ j)) =
        RNotes.Upstream.finiteQPochhammer w n * (1 - w ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch w w n * (1 - w * w ^ n) = _
      rw [ih, pow_succ, mul_comm (w ^ n) w]

private theorem p262c_G (w : ℂ) : rrG w = RNotes.PartI.Chapter03.G w := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p262c_poch, pow_two]

private theorem p262c_H (w : ℂ) : rrH w = RNotes.PartI.Chapter03.H w := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [p262c_poch, show n ^ 2 + n = n * (n + 1) by ring]

private theorem p262c_G_ne (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    rrG (x : ℂ) ≠ 0 := by
  rw [p262c_G]
  apply RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx1

private theorem p262c_R (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch02RReal x = RNotes.PartI.Chapter02.R x := by
  have ha : |x| < 1 := by
    simpa only [abs_of_pos hx0] using hx1
  unfold ch02RReal ch02R
  rw [p262c_H, p262c_G, mul_div_assoc,
    RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit x ha,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit x hx0 hx1).symm

private theorem p262c_K (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch02K x = RNotes.PartI.Chapter02.Entry_2_6_2.k x := by
  have hx20 : 0 < x ^ 2 := pow_pos hx0 2
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
  unfold ch02K RNotes.PartI.Chapter02.Entry_2_6_2.k
  rw [p262c_R x hx0 hx1, p262c_R (x ^ 2) hx20 hx21]


private theorem p262c_chi (x : ℝ) (hx : |x| < 1) :
    thetaChi (-(x : ℂ)) = (chi (-x) : ℂ) := by
  have hx2 : |x^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
  unfold thetaChi
  rw [neg_neg, neg_sq, ← Complex.ofReal_pow, chi_neg]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x (x^2) hx2).symm

private theorem p262c_t (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (ch02T1 ((Real.log q : ℝ) : ℂ)).re = t1 q ∧
    thetaChi (-Complex.exp (5 * ((Real.log q : ℝ) : ℂ))) ≠ 0 := by
  have hq5 : 0 < q^5 := pow_pos h0 _
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hqabs : |q| < 1 := by simpa only [abs_of_pos h0] using h1
  have hq5abs : |q^5| < 1 := by simpa only [abs_of_pos hq5] using hq51
  have hq5abs2 : |(q^5)^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hq5abs (by decide)
  have hchi : 0 < chi (-(q^5)) := by
    rw [chi_neg]
    exact qPochR_pos _ _ hq5abs hq5abs2
  have hr : Real.exp (Real.log q / 6) = q^((1:ℝ)/6) := by
    rw [Real.rpow_def_of_pos h0]
    congr 1 <;> ring
  have h5 : Real.exp (5 * Real.log q) = q^5 := by
    calc
      _ = (Real.exp (Real.log q))^5 := by rw [← Real.exp_nat_mul]; norm_num
      _ = _ := by rw [Real.exp_log h0]
  have hrC : Complex.exp (((Real.log q : ℝ) : ℂ) / 6) =
      ((q^((1:ℝ)/6) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) hr
  have hqC : Complex.exp ((Real.log q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5C : Complex.exp (5 * ((Real.log q : ℝ) : ℂ)) = ((q^5 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) h5
  constructor
  · unfold ch02T1
    rw [hrC, hqC, h5C, p262c_chi q hqabs, p262c_chi (q^5) hq5abs,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rfl
  · rw [h5C, p262c_chi (q^5) hq5abs]
    exact_mod_cast hchi.ne'

/-- U_val satisfies the parameterization from part01. -/
private theorem p262c_U_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    U_val q = R q ^ 5 := by
  obtain ⟨_, _, hU, _⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hU.symm

/-- V_val satisfies the parameterization from part02. -/
private theorem p262c_V_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    V_val q = R (q ^ 2) ^ 5 := by
  obtain ⟨_, _, _, hV⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hV.symm

/-- P_val^6 = 1/U_val - U_val - 11. -/
private theorem p262c_P_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    P_val q ^ 6 = 1 / U_val q - U_val q - 11 := by
  have hP : P_val q =
      E251 q / (q ^ ((1 : ℝ) / 6) * E251 (q^5)) := by
    simpa only [P_val, f, neg_neg, E251] using
      (Entry_2_5_1.part01 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  rw [hP, div_pow, mul_pow, hr, p262c_U_eq q hq0 hq1]
  simpa only [E251, T1RRAnalytic.E] using
    (T1RRAnalytic.rr_fifth_real q hq0 hq1).symm

/-- Q_val^6 = 1/V_val - V_val - 11. -/
private theorem p262c_Q_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := by
  have hQ : Q_val q =
      E251 (q^2) / (q ^ ((1 : ℝ) / 3) * E251 (q^10)) := by
    simpa only [Q_val, f, neg_neg, E251] using
      (Entry_2_5_1.part02 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : (q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) =
      q ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr6 : (q ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = q^2 := by
    rw [← hr2]
    calc
      ((q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ)) ^ (6 : ℕ) =
          ((q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ)) ^ (2 : ℕ) := by ring
      _ = q^2 := by rw [hr]
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 :=
    pow_lt_one₀ hq0.le hq1 (by decide)
  rw [hQ, div_pow, mul_pow, hr6, p262c_V_eq q hq0 hq1]
  have hp : (q ^ 2) ^ 5 = q ^ 10 := by ring
  simpa only [E251, T1RRAnalytic.E, hp] using
    (T1RRAnalytic.rr_fifth_real (q^2) hq20 hq21).symm

/-- P_val is positive. -/
private theorem p262c_P_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < P_val q := by
  unfold P_val
  exact div_pos (s1_pos251 q hq0 hq1) (t1_pos251 q hq0 hq1)

/-- Q_val is positive. -/
private theorem p262c_Q_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Q_val q := by
  unfold Q_val
  exact div_pos (s1_pos251 q hq0 hq1) (pow_pos (t1_pos251 q hq0 hq1) 2)

/-- The main connection theorem using reduced. -/
private theorem p262c_connection (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let k := k q
    let t := t1 q
    let s := s1 q
    let U := U_val q
    let V := V_val q
    let P := P_val q
    let Q := Q_val q
    0 < T1RRAlgebra.W k ∧ T1RRAlgebra.W k < 1/4 ∧
      t ^ 6 = T1RRAlgebra.W k * (1 - 4 * T1RRAlgebra.W k) / (1 + T1RRAlgebra.W k) ∧
      s ^ 2 = 1 - 4 * T1RRAlgebra.W k := by
  dsimp only
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  have ht0 : 0 < t1 q := t1_pos251 q hq0 hq1
  have hs0 : 0 < s1 q := s1_pos251 q hq0 hq1
  have hP0 : 0 < P_val q := p262c_P_pos q hq0 hq1
  have hQ0 : 0 < Q_val q := p262c_Q_pos q hq0 hq1
  have hU : U_val q = k q * ((1 - k q) / (1 + k q)) ^ 2 := by rfl
  have hV : V_val q = k q ^ 2 / ((1 - k q) / (1 + k q)) := by rfl
  have hP : P_val q ^ 6 = 1 / U_val q - U_val q - 11 := p262c_P_eq q hq0 hq1
  have hQ : Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := p262c_Q_eq q hq0 hq1
  have hPt : P_val q = s1 q / t1 q := by rfl
  have hQt : Q_val q = s1 q / t1 q ^ 2 := by rfl
  exact T1RRAlgebra.reduced (k q) (t1 q) (s1 q) (U_val q) (V_val q) (P_val q) (Q_val q)
    hk0 hk1 ht0 hs0 hP0 hQ0 hU hV hP hQ hPt hQt


/-- The actual sign of the discriminant, using the exact monotone
eta-product invariant at the endpoint. -/
private theorem p262c_signed_inverse (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let T := t1 q ^ 6
    0 < T ∧ T < 1 ∧ 0 ≤ D T ∧
      1 / k q - k q = (1-T+ch02Branch1 q*Real.sqrt (D T))/(2*T) := by
  let T := t1 q ^ 6
  let S := s1 q ^ 2
  let w := W (k q)
  obtain ⟨hw,hw4,hT,hS⟩ := p262c_connection q h0 h1
  have hT' : T=w*(1-4*w)/(1+w) := hT
  have hS' : S=1-4*w := hS
  obtain ⟨ht,ht1,hs,hquad,hS2,hD⟩ :=
    T1RRAlgebra.quadratic_data w T S hw hw4 hT' hS'
  have hd : 0≤D T := by rw [← hD]; positivity
  have hJ : S^2=J251 q*T := by
    dsimp only [S,T]
    rw [show (s1 q^2)^2=s1 q^4 by ring, s_four251 q h0 h1]
  have hmul : S*(1-T-8*w)=(J251 q-5)*T := by
    have he : S*(2*S-1-T)=S^2-5*T := by linear_combination hS2
    calc
      _ = S*(2*S-1-T) := by rw [hS']; ring
      _ = _ := he
      _ = _ := by rw [hJ]; ring
  have hsign : 1-T-8*w=ch02Branch1 q*Real.sqrt (D T) := by
    by_cases hq : q ≤ cutoff251
    · have hge : 5≤J251 q := J251_ge_at_cutoff q h0 hq
      have hnonneg : 0≤S*(1-T-8*w) := by
        rw [hmul]
        exact mul_nonneg (sub_nonneg.mpr hge) ht.le
      have hsgn : 0≤1-T-8*w :=
        nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hnonneg) hs
      have hq' : q ≤ Real.exp (-Real.pi*Real.sqrt (2/5 : ℝ)) := hq
      rw [ch02Branch1,if_pos hq',one_mul]
      exact sq_unique hsgn (Real.sqrt_nonneg _) (hD.trans (Real.sq_sqrt hd).symm)
    · have hle : J251 q≤5 := by
        rw [← J251_cutoff]
        exact J251_anti cutoff251_pos cutoff251_lt_one h0 h1 (le_of_not_ge hq)
      have hnonneg : 0≤S*(-(1-T-8*w)) := by
        have hh : 0≤(5-J251 q)*T := mul_nonneg (sub_nonneg.mpr hle) ht.le
        have he : S*(-(1-T-8*w))=(5-J251 q)*T := by
          linear_combination -hmul
        rwa [he]
      have hsgn : 0≤ -(1-T-8*w) :=
        nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hnonneg) hs
      have hsquare : (-(1-T-8*w))^2=(Real.sqrt (D T))^2 := by
        rw [neg_sq,hD,Real.sq_sqrt hd]
      have he := sq_unique hsgn (Real.sqrt_nonneg _) hsquare
      have hq' : ¬ q ≤ Real.exp (-Real.pi*Real.sqrt (2/5 : ℝ)) := hq
      rw [ch02Branch1,if_neg hq',neg_one_mul]
      linarith only [he]
  have h1w : 1/w=(1-T+ch02Branch1 q*Real.sqrt (D T))/(2*T) := by
    rw [← hsign]
    apply (div_eq_div_iff hw.ne' (show 2*T≠0 from mul_ne_zero (by norm_num) ht.ne')).2
    linear_combination 2*hquad
  have hk0 : 0<k q := T1RRAnalytic.k_pos q h0 h1
  have hk1 : k q<1 := T1RRAnalytic.k_lt_one q h0 h1
  have hz : 0<Z (k q) := by
    unfold Z
    have hp := mul_pos (show 0<1-k q by linarith) (show 0<1+k q by positivity)
    nlinarith only [hp]
  have hkw : 1/k q-k q=1/w := by
    dsimp only [w,W,Z]
    field_simp [hk0.ne', show 1-(k q)^2≠0 from hz.ne'] <;> ring
  exact ⟨ht,ht1,hd,hkw.trans h1w⟩

/-- Both signs of the first radical give a positive reciprocal pair.
The inverse difference identifies the required positive root. -/
private theorem p262c_radical (T e u : ℝ)
    (ht : 0<T) (ht1 : T<1) (hd : 0≤D T) (hu : 0<u)
    (he : e=1 ∨ e= -1)
    (hinv : 1/u-u=(1-T+e*Real.sqrt (D T))/(2*T)) :
    0≤1-T*A ∧ 0≤1-T*B ∧
      u=(Real.sqrt (1-T)-e*Real.sqrt (1-T*A))*
        (Real.sqrt (1-T*B)-Real.sqrt (1-T))/(4*T) := by
  obtain ⟨hA,_,hB,hB1,hABs,hABp⟩ := golden_data
  have hY : 0<1-T*B := by
    have hm := mul_lt_mul_of_pos_left hB1 ht
    linarith only [hm,ht1]
  have hX : 0≤1-T*A := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn hY
    rw [disc_factor] at hh
    exact (not_lt_of_ge hd) hh
  let c := Real.sqrt (1-T)
  let x := Real.sqrt (1-T*A)
  let y := Real.sqrt (1-T*B)
  have hc : 0<c := Real.sqrt_pos.2 (by linarith)
  have hx : 0≤x := Real.sqrt_nonneg _
  have hy : 0≤y := Real.sqrt_nonneg _
  have hc2 : c^2=1-T := Real.sq_sqrt (by linarith)
  have hx2 : x^2=1-T*A := Real.sq_sqrt hX
  have hy2 : y^2=1-T*B := Real.sq_sqrt hY.le
  have hxy : x*y=Real.sqrt (D T) := by
    apply sq_unique (mul_nonneg hx hy) (Real.sqrt_nonneg _)
    rw [mul_pow,hx2,hy2,disc_factor,Real.sq_sqrt hd]
  have he2 : e^2=1 := by
    rcases he with h|h <;> rw [h] <;> norm_num
  have hcX : c^2-(e*x)^2=(A-1)*T := by
    rw [mul_pow,he2,one_mul,hc2,hx2]
    ring
  have hyC : y^2-c^2=(1-B)*T := by rw [hy2,hc2]; ring
  have hcx : 0<c-e*x := by
    by_contra! hn
    have hle : c≤e*x := sub_nonpos.mp hn
    have hh := pow_le_pow_left₀ hc.le hle 2
    linarith only [hh,hcX,mul_pos (sub_pos.mpr hA) ht]
  have hyc : 0<y-c := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hy (sub_nonpos.mp hn) 2
    linarith only [hh,hyC,mul_pos (sub_pos.mpr hB1) ht]
  have h16 : (A-1)*(1-B)=16 := by
    linear_combination hABs-hABp
  let z := (c-e*x)*(y-c)/(4*T)
  have hz : 0<z := div_pos (mul_pos hcx hyc) (by positivity)
  have hi : 1/z=(c+e*x)*(y+c)/(4*T) := by
    apply (div_eq_iff hz.ne').2
    dsimp only [z]
    symm
    calc
      _=(c^2-(e*x)^2)*(y^2-c^2)/(16*T^2) := by
        field_simp [ht.ne'] <;> ring
      _=((A-1)*(1-B))*T^2/(16*T^2) := by rw [hcX,hyC]; ring
      _=1 := by rw [h16]; field_simp [ht.ne']
  have hzInv : 1/z-z=(1-T+e*Real.sqrt (D T))/(2*T) := by
    rw [hi]
    dsimp only [z]
    calc
      _=(c^2+e*(x*y))/(2*T) := by field_simp [ht.ne'] <;> ring
      _=_ := by rw [hc2,hxy]
  exact ⟨hX,hY.le,invsub_injective hu hz (hinv.trans hzInv.symm)⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter02.Entry_2_6_2 (k P_val Q_val U_val V_val)
open RNotes.PartI.Chapter02.T1RRAlgebra (W Z D sq_unique invsub_injective)
open RNotes.PartI.Chapter02.T1RRRadicals (A B golden_data disc_factor)
open scoped BigOperators
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re;
    let a : ℝ := ((Real.sqrt (5) + 1) / 2);
    let b : ℝ := ((Real.sqrt (5) - 1) / 2);
    (rrG ((q : ℂ))) ≠ 0 ∧
    (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    ((4 * (t ^ 6))) ≠ 0 ∧
    0 ≤ ((1 - (t ^ 6))) ∧
    0 ≤ ((1 - ((t ^ 6) * (a ^ 6)))) ∧
    0 ≤ ((1 - ((t ^ 6) * (b ^ 6)))) ∧
    ch02K (q) =
      (((Real.sqrt ((1 - (t ^ 6))) - (ch02Branch1 (q) * Real.sqrt ((1 - ((t ^ 6) * (a ^ 6)))))) * (Real.sqrt ((1 - ((t ^ 6) * (b ^ 6)))) - Real.sqrt ((1 - (t ^ 6))))) / (4 * (t ^ 6))) := by
  dsimp only
  obtain ⟨hT,hchi⟩ := p262c_t q hq0 hq1
  rw [hT,p262c_K q hq0 hq1]
  have hq20 : 0<q^2 := pow_pos hq0 _
  have hq21 : q^2<1 := pow_lt_one₀ hq0.le hq1 (by decide)
  let T := t1 q^6
  let e := ch02Branch1 q
  obtain ⟨ht,ht1,hd,hinv⟩ := p262c_signed_inverse q hq0 hq1
  have he : e=1 ∨ e= -1 := by
    dsimp only [e,ch02Branch1]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hk : 0<k q := T1RRAnalytic.k_pos q hq0 hq1
  obtain ⟨hX,hY,hval⟩ := p262c_radical T e (k q) ht ht1 hd hk he hinv
  have ht' : 0<T := ht
  have ht1' : T<1 := ht1
  refine ⟨p262c_G_ne q hq0 hq1, ?_, hchi, ?_, ?_, ?_, ?_, ?_⟩
  · first
    | exact p262c_G_ne (q^2) hq20 hq21
    | simpa only [Complex.ofReal_pow] using p262c_G_ne (q^2) hq20 hq21
  · exact ne_of_gt (mul_pos (by norm_num : (0:ℝ)<4) ht')
  · exact sub_nonneg.mpr ht1'.le
  · exact hX
  · exact hY
  · exact hval
