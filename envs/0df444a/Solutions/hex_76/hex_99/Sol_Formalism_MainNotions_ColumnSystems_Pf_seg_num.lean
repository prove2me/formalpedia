-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.seg_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:45:58.710178+00:00
-- url     : https://prove2.me/submissions/543165dc-abe9-4aea-a8d7-fa437dc59128

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {k Q a b' Y E0 N1 La m cm A0 mN e1 e2 : ℝ} (hk5 : 5 ≤ k) (hQ1 : 1 ≤ Q) (hb : 0 < b') (hba : b' ≤ a)
    (hY1 : 1 ≤ Y) (hE : 0 ≤ E0) (hN1 : 1 ≤ N1) (hLa1 : 1 ≤ La) (hkm : k = mN + 1) (hm4 : 1 ≤ mN)
    (hA0lo : a / (2 * Q) ≤ A0) (hkQ : k ^ 3 * Q ≤ b') (hm : 0 ≤ m) (hcm : cm < m + 1) (hcm0 : 0 ≤ cm) (t1 : 0 < e1)
    (_he2 : 0 < e2) (he21 : e2 ≤ e1) (hB : e1 + k * Q * (m + N1 * k) / b' + 1 / Y + k * E0 / a < 1 / 6) :
    cm ≤ A0 * N1 * La / k ∧ 0 ≤ mN * cm / A0 ∧ mN * cm / A0 ≤ 1 ∧ 0 ≤ mN * ((2 * a / (k * Y) + E0 + Q) / a) ∧
      (2 * a / (k * Y) + E0 + Q) / a ≤ 1 ∧ 0 ≤ (2 * a / (k * Y) + E0 + Q) / a ∧
      e1 + e2 + mN * cm / A0 + mN * ((2 * a / (k * Y) + E0 + Q) / a) ≤
        3 * (e1 + k * Q * (m + N1 * k) / b' + 1 / Y + k * E0 / a) := by
  have hk : 0 < k := by linarith
  have hQ : 0 < Q := by linarith
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hY : 0 < Y := by linarith
  have ha' : a ≠ 0 := ha.ne'
  have hk' : k ≠ 0 := hk.ne'
  have hY' : Y ≠ 0 := hY.ne'
  have hkQ : 0 < k * Q := mul_pos hk hQ
  have hNk : 5 ≤ N1 * k := by linarith [mul_nonneg (sub_nonneg.2 hN1) hk.le]
  have hX0 : 0 ≤ k * Q * (m + N1 * k) := mul_nonneg hkQ.le (by linarith)
  have hT0 : 0 ≤ k * Q * (m + N1 * k) / b' := div_nonneg hX0 hb.le
  have hEa0 : 0 ≤ k * E0 / a := div_nonneg (mul_nonneg hk.le hE) ha.le
  have hY0 : 0 < 1 / Y := one_div_pos.2 hY
  have hT : k * Q * (m + N1 * k) / b' < 1 / 6 := by linarith
  have hEa : k * E0 / a < 1 / 6 := by linarith
  have hX : k * Q * (m + N1 * k) < 1 / 6 * b' := (div_lt_iff₀ hb).mp hT
  have hE' : k * E0 < 1 / 6 * a := (div_lt_iff₀ ha).mp hEa
  have hX5 : k * Q * m + 5 * (k * Q) ≤ k * Q * (m + N1 * k) := by
    linarith [mul_nonneg hkQ.le (sub_nonneg.2 hNk)]
  have hkQm : k * Q * m + 5 * (k * Q) < 1 / 6 * a := by linarith
  have hkQm0 : 0 ≤ k * Q * m := mul_nonneg hkQ.le hm
  have hA0a : a ≤ A0 * (2 * Q) := (div_le_iff₀ (by linarith)).mp hA0lo
  have hA0 : 0 < A0 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 2 * Q)
    linarith
  have hkm1 : k * (m + 1) < A0 := by
    have h2 : k * (m + 1) * (2 * Q) < A0 * (2 * Q) := by linarith
    exact lt_of_mul_lt_mul_right h2 (by linarith)
  have hmNk : mN ≤ k := by linarith
  have hmN0 : 0 ≤ mN := by linarith
  have hPnum : mN * cm ≤ k * (m + 1) := mul_le_mul hmNk hcm.le hcm0 hk.le
  have hkY : 5 ≤ k * Y := by linarith [mul_le_mul hk5 hY1 (by norm_num) hk.le]
  have hw0 : 0 ≤ 2 * a / (k * Y) := div_nonneg (by linarith) (by linarith)
  have hw : 2 * a / (k * Y) ≤ 2 * a / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hkY (by linarith : (0 : ℝ) ≤ 2 * a / 5)]
  have hE30 : E0 < a / 30 := by linarith [mul_le_mul_of_nonneg_right hk5 hE]
  have hQa : Q < a / 150 := by linarith [mul_le_mul_of_nonneg_right hk5 hQ.le]
  have hnum : 2 * a / (k * Y) + E0 + Q ≤ a := by linarith
  have hr0 : 0 ≤ (2 * a / (k * Y) + E0 + Q) / a := div_nonneg (by linarith) ha.le
  have hr1 : (2 * a / (k * Y) + E0 + Q) / a ≤ 1 := by rw [div_le_one ha]; exact hnum
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = k * Q / a := ⟨_, rfl⟩
  have hSa : S * a = k * Q := by rw [hS]; field_simp
  have hS0 : 0 ≤ S := by rw [hS]; exact div_nonneg hkQ.le ha.le
  have hkS : k ≤ 2 * S * A0 := by
    have e : 2 * S * A0 * a = 2 * A0 * (k * Q) := by rw [← hSa]; ring
    have : k * a ≤ 2 * S * A0 * a := by linarith [mul_le_mul_of_nonneg_left hA0a hk.le]
    exact le_of_mul_le_mul_right this ha
  have hP : mN * cm / A0 ≤ 2 * S * (m + 1) := by
    rw [div_le_iff₀ hA0]
    have : k * (m + 1) ≤ 2 * S * A0 * (m + 1) := mul_le_mul_of_nonneg_right hkS (by linarith)
    linarith
  have hTS : S * (m + 5) ≤ k * Q * (m + N1 * k) / b' := by
    rw [le_div_iff₀ hb]
    have h1 : S * (m + 5) * b' ≤ S * (m + 5) * a :=
      mul_le_mul_of_nonneg_left hba (mul_nonneg hS0 (by linarith))
    have h2 : S * (m + 5) * a = k * Q * (m + 5) := by rw [← hSa]; ring
    linarith [mul_nonneg hkQ.le (sub_nonneg.2 hNk)]
  have hkr : k * ((2 * a / (k * Y) + E0 + Q) / a) = 2 * (1 / Y) + k * E0 / a + S := by
    rw [hS]; field_simp; try ring
  have hmr : mN * ((2 * a / (k * Y) + E0 + Q) / a) ≤ k * ((2 * a / (k * Y) + E0 + Q) / a) :=
    mul_le_mul_of_nonneg_right hmNk hr0
  have hSm : 0 ≤ S * m := mul_nonneg hS0 hm
  refine ⟨?_, ?_, ?_, ?_, hr1, hr0, ?_⟩
  · rw [le_div_iff₀ hk]
    have c1 : cm * k ≤ (m + 1) * k := mul_le_mul_of_nonneg_right hcm.le hk.le
    have c2 : A0 ≤ A0 * N1 * La := by
      have : 1 ≤ N1 * La := by linarith [mul_le_mul hN1 hLa1 (by norm_num) (by linarith)]
      linarith [mul_le_mul_of_nonneg_left this hA0.le]
    linarith
  · exact div_nonneg (mul_nonneg hmN0 hcm0) hA0.le
  · rw [div_le_one hA0]; linarith
  · exact mul_nonneg hmN0 hr0
  · linarith
end Formalism.MainNotions.ColumnSystems.Pf
