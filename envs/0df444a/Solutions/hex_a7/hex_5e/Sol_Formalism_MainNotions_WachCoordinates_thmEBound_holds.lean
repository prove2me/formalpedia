-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.thmEBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:29:57.664945+00:00
-- url     : https://prove2.me/submissions/e37c33f3-105f-4e75-baac-8b7f9f57805f

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_fd.hex_71.Thm_Formalism_MainNotions_WachCoordinates_cast_sup_le
import Theorems.hex_e1.hex_d5.Thm_Formalism_MainNotions_WachCoordinates_vPP1_le
import Theorems.hex_3c.hex_5c.Thm_Formalism_MainNotions_WachCoordinates_rF_le
import Theorems.hex_0c.hex_97.Thm_Formalism_MainNotions_WachCoordinates_sigPar_eq
import Theorems.hex_10.hex_3a.Thm_Formalism_TruncatedSeriesCounting_WachCoordinates_total_exponent_le_eight_hundred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution : ThmEBound 800 := by
  intro l hlp hl2 n _ j G S η h ty cuts arcLen H₁ H₂ hcuts hgh hH hHG
  have hl : 3 ≤ l := by
    have := hlp.two_le
    omega
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hne, hj, harc, -, -⟩ := hcuts
  have hg1 : 1 ≤ gPar G S η := le_max_right _ _
  have hGg : G ≤ gPar G S η :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hh1 : 1 ≤ h := le_trans hg1 hgh
  have hell : 1 ≤ ellMax cuts arcLen := by
    obtain ⟨c, hc⟩ := hne
    exact le_trans (harc c hc).1 (Finset.le_sup (f := arcLen) hc)
  have hlog : 0 ≤ Real.logb l h := by
    apply Real.logb_nonneg (by linarith)
    exact_mod_cast hh1
  have hrr : ((rrPar l n H₁ H₂ cuts : ℕ) : ℝ) ≤
      20 * ((G : ℝ) / l + (h : ℝ) / ((l : ℝ) - 1) ^ (j + 1) + Real.logb l h + 1) := by
    unfold rrPar
    apply cast_sup_le
    · have : 0 ≤ (h : ℝ) / ((l : ℝ) - 1) ^ (j + 1) := by
        apply div_nonneg (by positivity); apply pow_nonneg; linarith
      positivity
    · intro c hc
      rw [Nat.cast_max]
      apply max_le
      · exact rF_le l hl n H₁ G h j c hh1 (fun x => (hH x).1) fun k h1 h2 => (hHG c hc k h1 h2).1
      · exact rF_le l hl n H₂ G h j c hh1 (fun x => (hH x).2) fun k h1 h2 => (hHG c hc k h1 h2).2
  have hkap : ((kapPar l (gPar G S η) h (ellMax cuts arcLen) : ℕ) : ℝ) ≤
      (ellMax cuts arcLen : ℝ) + 20 * (gPar G S η : ℝ) * (1 + (ellMax cuts arcLen : ℝ)) +
        5 * (4 * (gPar G S η : ℝ) / ((l : ℝ) - 1) + Real.logb l (2 * h)) := by
    unfold kapPar
    apply cast_sup_le
    · have h1 : 0 ≤ Real.logb l (2 * (h : ℝ)) := by
        apply Real.logb_nonneg (by linarith)
        have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
        linarith
      have h2 : 0 ≤ 4 * (gPar G S η : ℝ) / ((l : ℝ) - 1) := by
        apply div_nonneg (by positivity); linarith
      positivity
    · intro w hw
      rw [Finset.mem_product, Finset.mem_product] at hw
      exact vPP1_le l hlp (by omega) _ _ _ _ _ _ hw.1 hw.2.1 hw.2.2
  have hE := Formalism.TruncatedSeriesCounting.WachCoordinates.total_exponent_le_eight_hundred l hl G (gPar G S η) h j (ellMax cuts arcLen)
    (rrPar l n H₁ H₂ cuts : ℝ) (kapPar l (gPar G S η) h (ellMax cuts arcLen) : ℝ)
    hj hGg hg1 hgh hell hrr hkap
  have heq : (ePar l n j (gPar G S η) h H₁ H₂ cuts arcLen : ℝ) =
      Formalism.TruncatedSeriesCounting.WachCoordinates.eE l (gPar G S η) h j (ellMax cuts arcLen) (rrPar l n H₁ H₂ cuts : ℝ)
        (kapPar l (gPar G S η) h (ellMax cuts arcLen) : ℝ) := by
    unfold ePar initialExponentBound Formalism.TruncatedSeriesCounting.WachCoordinates.eE Formalism.TruncatedSeriesCounting.WachCoordinates.a0E
    rw [sigPar_eq]
    push_cast
    ring
  rw [heq]
  exact hE
end Formalism.MainNotions.WachCoordinates
