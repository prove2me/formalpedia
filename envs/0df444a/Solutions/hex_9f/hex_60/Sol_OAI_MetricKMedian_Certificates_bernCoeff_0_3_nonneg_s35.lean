-- Prove2me | solution 1 for OAI.MetricKMedian.Certificates.bernCoeff_0_3_nonneg_s35
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T15:13:04.820063+00:00
-- url     : https://prove2.me/submissions/439f15c3-26e7-48e5-90df-5c995aa08a3a

import Mathlib
import Definitions.hex_a7.hex_50.Def_OAIQ035K002
import Theorems.hex_83.hex_d7.Thm_OAI_MetricKMedian_Certificates_B1_0_3_positive_s35
import Theorems.hex_4a.hex_e3.Thm_OAI_MetricKMedian_Certificates_discr_0_3_positive_s35

section
-- module Solutions.Q224_RR.KMedian_Analysis_BernsteinFalse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.Certificates

private theorem B0_0_3_nonneg_part0 {X : ℝ} (ha : 0 ≤ X) (hb : X ≤ 1) :
    0 ≤ B0 false 3 X := by
  have hu : 0 ≤ X - 0 := sub_nonneg.mpr ha
  have hv : 0 ≤ 1 - X := sub_nonneg.mpr hb
  have hcert : 0 ≤ B0 false 3 X - 0 := by
    calc
      0 ≤ (81176144847679 / 97656250000000) * (X - 0) ^ 2 * (1 - X) ^ 9 +
      (6234710152003187 / 781250000000000) * (X - 0) ^ 3 * (1 - X) ^ 8 +
      (106755787483068701 / 3125000000000000) * (X - 0) ^ 4 * (1 - X) ^ 7 +
      (535105795837571509 / 6250000000000000) * (X - 0) ^ 5 * (1 - X) ^ 6 +
      (108221819738623917 / 781250000000000) * (X - 0) ^ 6 * (1 - X) ^ 5 +
      (46923443113549031 / 312500000000000) * (X - 0) ^ 7 * (1 - X) ^ 4 +
      (341064070909420707 / 3125000000000000) * (X - 0) ^ 8 * (1 - X) ^ 3 +
      (64187676200066127 / 1250000000000000) * (X - 0) ^ 9 * (1 - X) ^ 2 +
      (7105170406057 / 500000000000) * (X - 0) ^ 10 * (1 - X) ^ 1 +
      (88271 / 50000) * (X - 0) ^ 11 * (1 - X) ^ 0 := by positivity
      _ = B0 false 3 X - 0 := by
        dsimp only [p, v, k, h, pSeries, aSeries, bit, d, H, c, N, l, hh, uZero, uOne, Tk, T1, T2, Q0, Q1, Y, Yprime, B0, B1, B2, discr, total]
        norm_num
        ring
  linarith only [hcert]

theorem B0_0_3_nonneg {X : ℝ} (ha : 0 ≤ X) (hb : X ≤ 1) :
    0 ≤ B0 false 3 X := by
  exact B0_0_3_nonneg_part0 ha hb

private theorem B2_0_3_positive_part0 {X : ℝ} (ha : 0 ≤ X) (hb : X ≤ (3 / 200)) :
    (1 / 1000000) ≤ B2 false 3 X := by
  have hu : 0 ≤ X - 0 := sub_nonneg.mpr ha
  have hv : 0 ≤ (3 / 200) - X := sub_nonneg.mpr hb
  have hcert : 0 ≤ B2 false 3 X - (1 / 1000000) := by
    calc
      0 ≤ (48015873681706188800 / 19683) * (X - 0) ^ 0 * ((3 / 200) - X) ^ 9 +
      (145202067927278313472 / 6561) * (X - 0) ^ 1 * ((3 / 200) - X) ^ 8 +
      (14636537738370529063808 / 164025) * (X - 0) ^ 2 * ((3 / 200) - X) ^ 7 +
      (286878563124849123327976 / 1366875) * (X - 0) ^ 3 * ((3 / 200) - X) ^ 6 +
      (32532187927172237213074301 / 102515625) * (X - 0) ^ 4 * ((3 / 200) - X) ^ 5 +
      (6558494891089719261149911907 / 20503125000) * (X - 0) ^ 5 * ((3 / 200) - X) ^ 4 +
      (881458596444504296454383930761 / 4100625000000) * (X - 0) ^ 6 * ((3 / 200) - X) ^ 3 +
      (38078692680648783899065817036731 / 410062500000000) * (X - 0) ^ 7 * ((3 / 200) - X) ^ 2 +
      (959570002324248521125178610414701 / 41006250000000000) * (X - 0) ^ 8 * ((3 / 200) - X) ^ 1 +
      (32240932159727937682542517623759527 / 12301875000000000000) * (X - 0) ^ 9 * ((3 / 200) - X) ^ 0 := by positivity
      _ = B2 false 3 X - (1 / 1000000) := by
        dsimp only [p, v, k, h, pSeries, aSeries, bit, d, H, c, N, l, hh, uZero, uOne, Tk, T1, T2, Q0, Q1, Y, Yprime, B0, B1, B2, discr, total]
        norm_num
        ring
  linarith only [hcert]

theorem B2_0_3_positive {X : ℝ} (ha : 0 ≤ X) (hb : X ≤ (3 / 200)) :
    (1 / 1000000) ≤ B2 false 3 X := by
  exact B2_0_3_positive_part0 ha hb


end MetricKMedian.Certificates
end
end

end OAI
end

section
-- module Solutions.Q224_RR.KMedian_Analysis_QuadraticEnvelopes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.Certificates

private theorem quadratic_of_discriminant {a b c r : ℝ} (ha : 0 ≤ a)
    (hd : 0 < 4*a*c-b^2) : 0 ≤ a+b*r+c*r^2 := by
  have hc : 0 < c := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hn)
    nlinarith only [hp, hd, sq_nonneg b]
  have hs := sq_nonneg (2*c*r+b)
  have hid : (2*c*r+b)^2+(4*a*c-b^2) = 4*c*(a+b*r+c*r^2) := by ring
  have hprod : 0 < c*(a+b*r+c*r^2) := by nlinarith only [hs, hd, hid]
  exact (pos_of_mul_pos_right hprod hc.le).le

theorem bernCoeff_0_3_nonneg_s35_oai {X r : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (hr0 : 0 ≤ r) (_hr : r ≤ 1) : 0 ≤ bernCoeff false 3 X r := by
  have ha := B0_0_3_nonneg hX0 hX
  unfold bernCoeff
  by_cases hcut : X ≤ 3/200
  · have hb := B1_0_3_positive_s35 hX0 hcut
    have hc := B2_0_3_positive hX0 hcut
    exact add_nonneg (add_nonneg ha (mul_nonneg (by linarith) hr0))
      (mul_nonneg (by linarith) (sq_nonneg r))
  · have hd := discr_0_3_positive_s35 (le_of_not_ge hcut) hX
    exact quadratic_of_discriminant ha (by dsimp only [discr] at hd <;> linarith)

end MetricKMedian.Certificates


end
end

end OAI
end

theorem solution : type_of% @OAI.MetricKMedian.Certificates.bernCoeff_0_3_nonneg_s35_oai := @OAI.MetricKMedian.Certificates.bernCoeff_0_3_nonneg_s35_oai
