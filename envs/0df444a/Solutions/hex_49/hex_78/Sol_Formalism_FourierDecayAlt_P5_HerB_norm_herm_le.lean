-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_herm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:01:09.284132+00:00
-- url     : https://prove2.me/submissions/fb47fb96-8d64-4381-9d4e-5468cdef6e04

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_16.hex_20.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_sub_left
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
import Theorems.hex_fb.hex_5f.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_symm
import Theorems.hex_32.hex_13.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_self_real
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P5_HerB_hpk_herm
import Theorems.hex_48.hex_70.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_sub
import Theorems.hex_b9.hex_52.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_smul
import Theorems.hex_29.hex_a6.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_perp_le
import Theorems.hex_27.hex_8c.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_sub_expand
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_smul
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution {a b c : Fin (2 * r + k + 1) → ℂ} (ha : inWb k r a) (hb : inWb k r b) (hc : inWb k r c)
    (hbn : (herm (Hpk k r) b b).re < 0) :
    ‖herm (Hpk k r) a c‖ ≤ (herm (Hpk k r) a a).re + (herm (Hpk k r) c c).re +
      (-(herm (Hpk k r) b b).re)⁻¹ * (‖herm (Hpk k r) a b‖ ^ 2 + ‖herm (Hpk k r) c b‖ ^ 2 +
        ‖herm (Hpk k r) a b‖ * ‖herm (Hpk k r) c b‖) := by
  set H := Hpk k r with hHdef
  have hH : Hᴴ = H := hpk_herm k r
  set T : ℝ := -(herm H b b).re with hTdef
  have hTpos : 0 < T := by rw [hTdef]; linarith
  set t : ℝ := T⁻¹ with htdef
  have htT : (t : ℂ) * (T : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, htdef, inv_mul_cancel₀ hTpos.ne', Complex.ofReal_one]
  have hbb : herm H b b = -(T : ℂ) := by
    rw [hb_self_real H hH b, hTdef]; push_cast; ring
  set X := herm H a b with hX
  set Z := herm H c b with hZ
  have hXn : X * star X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hZn : Z * star Z = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hst : star (t : ℂ) = (t : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  set α : ℂ := -((t : ℂ) * X) with hα
  set γ : ℂ := -((t : ℂ) * Z) with hγ
  have hsα : star α = -((t : ℂ) * star X) := by rw [hα, star_neg, star_mul', hst]
  have hsγ : star γ = -((t : ℂ) * star Z) := by rw [hγ, star_neg, star_mul', hst]
  have hba : herm H b a = star X := hb_symm H hH a b
  have hbc : herm H b c = star Z := hb_symm H hH c b
  have ha' : inWb k r (a - α • b) := inWb_sub ha (inWb_smul α hb)
  have hc' : inWb k r (c - γ • b) := inWb_sub hc (inWb_smul γ hb)
  have ha'b : herm H (a - α • b) b = 0 := by
    rw [hb_sub_left, hb_smul_left, hbb, ← hX, hα]
    linear_combination (-X) * htT
  have hc'b : herm H (c - γ • b) b = 0 := by
    rw [hb_sub_left, hb_smul_left, hbb, ← hZ, hγ]
    linear_combination (-Z) * htT
  have eac := hb_sub_expand H a c b α γ
  rw [← hX, hbc, hsγ, hbb] at eac
  have eaa := hb_sub_expand H a a b α α
  rw [← hX, hba, hsα, hbb] at eaa
  have ecc := hb_sub_expand H c c b γ γ
  rw [← hZ, hbc, hsγ, hbb] at ecc
  have hac : herm H a c = herm H (a - α • b) (c - γ • b) - (t : ℂ) * X * star Z := by
    rw [eac, hα]
    linear_combination ((t : ℂ) * X * star Z) * htT
  have haa' : herm H (a - α • b) (a - α • b) = herm H a a + ((t * ‖X‖ ^ 2 : ℝ) : ℂ) := by
    rw [eaa, hα]; push_cast at hXn ⊢
    linear_combination ((2 : ℂ) * t - t * t * T) * hXn + (-(t * ‖X‖ ^ 2 : ℂ)) * htT
  have hcc' : herm H (c - γ • b) (c - γ • b) = herm H c c + ((t * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ecc, hγ]; push_cast at hZn ⊢
    linear_combination ((2 : ℂ) * t - t * t * T) * hZn + (-(t * ‖Z‖ ^ 2 : ℂ)) * htT
  have hperp := norm_perp_le hb hbn ha' hc' ha'b hc'b
  rw [haa', hcc', Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hperp
  have ht0 : 0 ≤ t := inv_nonneg.mpr hTpos.le
  have hn : ‖(t : ℂ) * X * star Z‖ = t * (‖X‖ * ‖Z‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_star]; ring
  rw [hac]
  calc ‖herm H (a - α • b) (c - γ • b) - (t : ℂ) * X * star Z‖
      ≤ ‖herm H (a - α • b) (c - γ • b)‖ + ‖(t : ℂ) * X * star Z‖ := norm_sub_le _ _
    _ ≤ _ := by rw [hn]; nlinarith
end Formalism.FourierDecayAlt.P5.HerB
