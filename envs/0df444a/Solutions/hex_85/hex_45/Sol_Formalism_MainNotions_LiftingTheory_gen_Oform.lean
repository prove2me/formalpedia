-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_Oform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:16:23.157215+00:00
-- url     : https://prove2.me/submissions/819f0444-f037-4827-854e-e44fa74cd595

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_e9.hex_14.Thm_Formalism_MainNotions_LiftingTheory_gen_cW_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (l : ℕ) (hl : 3 ≤ l) (H j : ℕ) (G r : ℝ) (hG : 0 ≤ G)
    (h : r ≤ (2 * G + (Formalism.RepresentationBoundsCohomology.N2.cW l H : ℝ) + 3) * (l : ℝ) / (((l : ℝ) - 1) * ((l : ℝ) - 2))
      + (H : ℝ) * (l : ℝ) / ((l : ℝ) - 1) ^ (j + 2) + (Formalism.RepresentationBoundsCohomology.N2.cW l H : ℝ)) :
    r ≤ 10 * (G / l + (H : ℝ) / ((l : ℝ) - 1) ^ (j + 1) + (1 + Real.log ((H : ℝ) + 1))) := by
  have hl' : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set L : ℝ := (l : ℝ) with hL
  set c : ℝ := (Formalism.RepresentationBoundsCohomology.N2.cW l H : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcle : c ≤ 2 + Real.log ((H : ℝ) + 1) := gen_cW_le l H hl
  have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h1 : (0 : ℝ) < L - 1 := by linarith
  have h2 : (0 : ℝ) < L - 2 := by linarith
  have h12 : (0 : ℝ) < (L - 1) * (L - 2) := mul_pos h1 h2
  have hL0 : (0 : ℝ) < L := by linarith

  have a1 : L / ((L - 1) * (L - 2)) ≤ 3 / 2 := by
    rw [div_le_iff₀ h12]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * L - 2) (by linarith : (0 : ℝ) ≤ L - 3)]
  have a2 : L / ((L - 1) * (L - 2)) ≤ (9 / 2) / L := by
    rw [div_le_div_iff₀ h12 hL0]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7 * L - 6) (by linarith : (0 : ℝ) ≤ L - 3)]
  have t1 : (2 * G + c + 3) * L / ((L - 1) * (L - 2)) ≤ 9 * (G / L) + (c + 3) * (3 / 2) := by
    have : (2 * G + c + 3) * L / ((L - 1) * (L - 2)) =
        2 * G * (L / ((L - 1) * (L - 2))) + (c + 3) * (L / ((L - 1) * (L - 2))) := by ring
    rw [this]
    have b1 : 2 * G * (L / ((L - 1) * (L - 2))) ≤ 2 * G * ((9 / 2) / L) :=
      mul_le_mul_of_nonneg_left a2 (by linarith)
    have b2 : (c + 3) * (L / ((L - 1) * (L - 2))) ≤ (c + 3) * (3 / 2) :=
      mul_le_mul_of_nonneg_left a1 (by linarith)
    have b3 : 2 * G * ((9 / 2) / L) = 9 * (G / L) := by ring
    linarith
  have t2 : (H : ℝ) * L / (L - 1) ^ (j + 2) ≤ (3 / 2) * ((H : ℝ) / (L - 1) ^ (j + 1)) := by
    have hp : (0 : ℝ) < (L - 1) ^ (j + 1) := pow_pos h1 _
    have : (H : ℝ) * L / (L - 1) ^ (j + 2) = ((H : ℝ) / (L - 1) ^ (j + 1)) * (L / (L - 1)) := by
      rw [pow_succ (L - 1) (j + 1)]
      field_simp
    rw [this, mul_comm (3 / 2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ h1]
    linarith
  have hq : (0 : ℝ) ≤ (H : ℝ) / (L - 1) ^ (j + 1) := by positivity
  have hg : (0 : ℝ) ≤ G / L := by positivity
  have hlog : (0 : ℝ) ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith
end Formalism.MainNotions.LiftingTheory
