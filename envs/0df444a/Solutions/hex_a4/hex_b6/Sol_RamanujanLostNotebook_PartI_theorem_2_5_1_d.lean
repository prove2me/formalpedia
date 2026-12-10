-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_5_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:35:13.120867+00:00
-- url     : https://prove2.me/submissions/2a9cd61e-5ac9-4c40-b967-b24d6d4d9988

import Definitions.hex_a3.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch2
import Definitions.hex_df.hex_95.Def_RamanujanLostNotebook_PartI_ch02_ch02S2
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_af.hex_7c.Def_RNotes_PartI_Chapter02_T2Algebra
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_5_1_d`

Title: Real radical branch for the theta ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.5.1, p. 77.
Follows from: only in part, from `RNotes.PartI.Chapter02.T2Algebra.select_root`. Only the abstract algebraic core: `T2Algebra.select_root` shows s = (A t + sqrt (D t))/2 (A t = 1-2t-2t^2+t^3, D t = 1-4t-10t^3-4t^5+t^6, the node's formula) from the quartic and the branch condition 5 t^3 <= s^2, for real 0<t<=1/3, 0<s. rnote has no statement that s2 (phi-quotient) satisfies this, and nothing for the `ch02Branch2` sign beyond the + branch. Confidence low.
Difference: abstract in `t s : ℝ`: hypotheses `0<t`, `t ≤ 1/3`, `0<s`, quartic `s^4 - B t s^2 + 25 t^6 = 0` and `5 t^3 ≤ s^2` are not discharged for the concrete `t = t2 q`, `s = s2 q`; discharging them needs `T2Analytic` machinery (PQ_ge_cutoff etc.), only proved for q ≤ exp(-pi sqrt 2)
Difference: node covers all 0<q<1 with `ch02Branch2 q` sign (+1 up to exp(-pi sqrt 2), -1 beyond); rnote branch condition gives only the + root
Difference: node `t`,`s` are real parts of complex `ch02T2`/`ch02S2` at `log q` (platform theta/eulerF definitions), rnote works with real products
Difference: extra conjuncts in the node: `thetaPhi/thetaChi ≠ 0`, discriminant `0 ≤ 1 - 4t - 10 t^3 - 4 t^5 + t^6`
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T2Algebra
open RNotes.PartI.Chapter02.T2Analytic

private theorem t251d_chi (x : ℝ) (hx : |x| < 1) :
    thetaChi (-(x : ℂ)) = (chi (-x) : ℂ) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
  unfold thetaChi
  rw [neg_neg, neg_sq, ← Complex.ofReal_pow, chi_neg]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x (x ^ 2) hx2).symm

private theorem t251d_phi (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    thetaPhi (-(x : ℂ)) = (phi (-x) : ℂ) := by
  have hxabs : |x| < 1 := by
    simpa only [abs_of_pos hx0] using hx1
  have hxc : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hxabs
  have hseries :
      thetaPhi (-(x : ℂ)) =
        RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (x : ℂ) := by
    calc
      thetaPhi (-(x : ℂ)) = RNotes.PartI.Chapter11.phi (-(x : ℂ)) := by
        unfold thetaPhi RNotes.PartI.Chapter11.phi
        apply tsum_congr
        intro n
        have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
          push_cast
          exact sq_abs n
        rw [← zpow_natCast, hn]
      _ = _ := by
        rw [RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
        rfl
  have hprod :=
    RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient
      (x : ℂ) hxc
  have hnum := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x hxabs
  have hden0 :=
    RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (-x) x hxabs
  have hden : (qPochR (-x) x : ℂ) =
      RNotes.qPochhammerInfinity (-(x : ℂ)) (x : ℂ) := by
    simpa only [Complex.ofReal_neg] using hden0
  rw [hseries, hprod]
  change RNotes.qPochhammerInfinity (x : ℂ) (x : ℂ) /
      RNotes.qPochhammerInfinity (-(x : ℂ)) (x : ℂ) =
        (phi (-x) : ℂ)
  have hnum' : (qPochR x x : ℂ) =
      RNotes.qPochhammerInfinity (x : ℂ) (x : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using hnum
  rw [← hnum', ← hden]
  simp only [phi, neg_neg, Complex.ofReal_div]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T2Algebra
open RNotes.PartI.Chapter02.T2Analytic
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re;
    let s : ℝ := (ch02S2 (((Real.log q : ℝ) : ℂ))).re;
    (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))) ∧
    s =
      (((((1 - (2 * t)) - ((2 * t) * t)) + (t ^ 3)) + (ch02Branch2 (q) * Real.sqrt (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))))) / 2) := by
  dsimp only
  let r : ℝ := q ^ ((1 : ℝ) / 5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hr5 : r ^ 5 = q := fifth_root q hq0
  have hr25 : r ^ 25 = q ^ 5 := by rw [← hr5]; ring
  have hv0 : 0 < r ^ 25 := pow_pos hr0 _
  have hv1 : r ^ 25 < 1 := pow_lt r hr0 hr1 25 (by decide)
  have ha : |r| < 1 := by simpa [abs_of_pos hr0] using hr1
  have hb : |r ^ 25| < 1 := by simpa [abs_of_pos hv0] using hv1
  have hroot : Real.exp (Real.log q / 5) = r := by
    dsimp [r]
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have hrootC : Complex.exp ((Real.log q : ℂ) / 5) = (r : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) hroot
  have h5 : Real.exp (5 * Real.log q) = r ^ 25 := by
    rw [hr25]
    calc
      _ = (Real.exp (Real.log q)) ^ 5 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log q) 5
      _ = _ := by rw [Real.exp_log hq0]
  have h5C : Complex.exp (5 * (Real.log q : ℂ)) = (↑(r ^ 25) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) h5
  let t := tR r
  let p := P r
  let p2 := P (r ^ 2)
  let s := p * t
  have ht : 0 < t := tR_pos r hr0 hr1
  have htb : t ≤ 1/3 := tR_le_third r hr0 hr1
  have hp : 0 < p := P_pos r hr0 hr1
  have hp2 : 0 < p2 := P_pos _ (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  have hs : 0 < s := mul_pos hp ht
  have hTreal : t = r * chi (-r) / chi (-(r ^ 25)) := by
    dsimp [t, tR, ratio, poch]
    simp only [pow_one, chi_neg]
    ring
  have hT : ch02T2 (Real.log q : ℂ) = (t : ℂ) := by
    unfold ch02T2
    rw [hrootC, h5C, t251d_chi r ha, t251d_chi (r ^ 25) hb,
      hTreal, Complex.ofReal_div, Complex.ofReal_mul]
  have hphi (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      phi (-x) = E x * chi (-x) := by
    have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
    have hx2 : |x ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
    have hA := qPochR_pos x (x ^ 2) hx hx2
    have h := qPochR_euler x hx
    have hi : qPochR (-x) x = (qPochR x (x ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left h
    simp only [phi, neg_neg, chi_neg]
    rw [hi, div_inv_eq_mul]
  have hc (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : 0 < chi (-x) := by
    rw [chi_neg]
    exact qPochR_pos _ _ (by simpa [abs_of_pos hx0] using hx1)
      (abs_pow_lt x hx0 hx1 2 (by decide))
  have hcv := hc (r ^ 25) hv0 hv1
  have hev := E_pos (r ^ 25) hv0 hv1
  have hSreal : phi (-r) / phi (-(r ^ 25)) = s := by
    rw [hphi r hr0 hr1, hphi (r ^ 25) hv0 hv1]
    dsimp [s, p, P]
    rw [hTreal]
    field_simp [hr0.ne', hcv.ne', hev.ne'] <;> ring
  have hS : ch02S2 (Real.log q : ℂ) = (s : ℂ) := by
    unfold ch02S2
    rw [hrootC, h5C, t251d_phi r hr0 hr1, t251d_phi (r ^ 25) hv0 hv1,
      ← Complex.ofReal_div, hSreal]
  have htPQ : t = p / p2 := tR_eq_PQ r hr0 hr1
  have htp : t * p2 = p := (eq_div_iff hp2.ne').mp htPQ
  have hP : p = s / t := by dsimp [s]; field_simp [ht.ne']
  have hQ : p2 = s / t ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
    dsimp [s]
    linear_combination t * htp
  let u := R q
  let v := R (q ^ 2)
  have hu : 0 < u := R_pos q hq0 hq1
  have hv : 0 < v := R_pos _ (pow_pos hq0 _) (pow_lt q hq0 hq1 2 (by decide))
  have hPu := first_power r hr0 hr1
  rw [hr5] at hPu
  have hPv := first_power (r ^ 2) (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  rw [show (r ^ 2)^5 = q^2 by rw [← hr5]; ring] at hPv
  have hden : v + u ^ 2 ≠ 0 := by positivity
  have hcross := (div_eq_iff hden).mp
    (RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q hq0 hq1)
  have hc0 : cross u v = 0 := by unfold cross; linear_combination hcross
  have hM := etaPoly_of_cross u v p p2 hu hv hPu hPv hc0
  have hquart := quartic_of_eta t s p p2 ht hs hP hQ hM
  let w := 5 * t ^ 3 / s
  have hw : 0 < w := by dsimp [w]; positivity
  have hsw : s * w = 5 * t ^ 3 := by dsimp [w]; field_simp [hs.ne']
  have hsw2 : s ^ 2 * w ^ 2 = 25 * t ^ 6 := by
    calc
      _ = (s*w)^2 := by ring
      _ = _ := by rw [hsw]; ring
  have hh : s^2*(s^2+w^2-B t)=0 := by
    linear_combination hquart+hsw2
  have hsum : s^2+w^2=B t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs.ne'))
  have hplus : (s+w)^2=A t^2 := by
    linear_combination hsum+2*hsw-A_square t
  have hA := sq_unique (by positivity : 0 ≤ s+w) (A_pos t ht htb).le hplus
  have hminus : (s-w)^2=D t := by
    have hD : D t=B t-10*t^3 := by unfold D B; ring
    linear_combination hsum-2*hsw-hD
  have hd : 0 ≤ D t := hminus ▸ sq_nonneg (s-w)
  have hprod : s * (s-w) = (p*p2-5)*t^3 := by
    calc
      _ = s^2-5*t^3 := by linear_combination -hsw
      _ = _ := by
        rw [hP, hQ]
        field_simp [ht.ne'] <;> ring
  have hsign : s-w = ch02Branch2 q * Real.sqrt (D t) := by
    by_cases hcase : q ≤ Real.exp (-Real.pi*Real.sqrt 2)
    · have hle : r ≤ r0 := by
        by_contra! hn
        have hh : r0^5 < r^5 := by gcongr <;> exact r0_pos.le
        rw [r0_pow, hr5] at hh
        exact (not_lt_of_ge hcase) hh
      have hPQ := PQ_ge_cutoff r hr0 hr1 hle
      have hn : 0 ≤ s*(s-w) := by rw [hprod]; exact mul_nonneg (sub_nonneg.mpr hPQ) (pow_nonneg ht.le _)
      have hsw0 := nonneg_of_mul_nonneg_right hn hs
      rw [ch02Branch2, if_pos hcase, one_mul, ← hminus, Real.sqrt_sq_eq_abs, abs_of_nonneg hsw0]
    · have hle : r0 ≤ r := by
        by_contra! hn
        have hh : r^5 < r0^5 := by gcongr <;> exact hr0.le
        rw [r0_pow, hr5] at hh
        exact hcase hh.le
      have hPQ : p*p2 ≤ 5 := by
        rw [← PQ_at_cutoff]
        exact mul_le_mul (P_anti r0_pos r0_lt_one hr0 hr1 hle)
          (P_anti (pow_pos r0_pos _) (pow_lt r0 r0_pos r0_lt_one 2 (by decide))
            (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
            (pow_le_pow_left₀ r0_pos.le hle 2)) hp2.le (P_pos r0 r0_pos r0_lt_one).le
      have hn : s*(s-w) ≤ 0 := by rw [hprod]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPQ) (pow_nonneg ht.le _)
      have hn' : 0 ≤ s * (-(s-w)) := by rw [mul_neg]; exact neg_nonneg.mpr hn
      have hsw0 := neg_nonneg.mp (nonneg_of_mul_nonneg_right hn' hs)
      rw [ch02Branch2, if_neg hcase, neg_one_mul, ← hminus, Real.sqrt_sq_eq_abs, abs_of_nonpos hsw0]
      ring
  rw [hT, hS, Complex.ofReal_re, Complex.ofReal_re]
  refine ⟨?_, ?_, hd, ?_⟩
  · rw [h5C, t251d_phi (r^25) hv0 hv1, hphi (r^25) hv0 hv1]
    exact_mod_cast (mul_pos hev hcv).ne'
  · rw [h5C, t251d_chi (r^25) hb]
    exact_mod_cast hcv.ne'
  · change s = (1-2*t-2*t*t+t^3+ch02Branch2 q*Real.sqrt (D t))/2
    rw [← hsign]
    unfold A at hA
    linarith only [show 2*t*t = 2*t^2 by ring, hA]
