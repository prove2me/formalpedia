-- Prove2me | solution 1 for GlobalTheory.Survey.CongruenceBoundParameters.window_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:23.453124+00:00
-- url     : https://prove2.me/submissions/27acccd1-827f-4d8b-93d0-6b4e0834dc1d

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CongruenceBoundParameters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseSizes_lStar_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CongruenceBoundParameters
namespace GlobalTheory.Survey.CongruenceBoundParameters
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (W : ℝ) (hW : W ∈ baseSizes L) (n : ℤ)
    (hn : n ∈ window L W) : 0 < n := by
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have ht : (7 : ℝ) ≤ D.R.t := by
    have := D.R.three_m_lt_t; have := D.R.two_le_m; exact_mod_cast (by omega : 7 ≤ D.R.t)
  have hn1 : (1 : ℝ) ≤ D.R.n := by exact_mod_cast (show 1 ≤ D.R.n from D.R.ord_pos)
  have hx : 1 < L.sc.x := L.sc.one_lt_alt
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hl := lStar_pos L
  have hη := L.etaSz_pos
  have hX : 1 ≤ L.sc.X' := Real.one_le_exp (by positivity)
  have hb' : 0 < L.sc.b' := by unfold Scale.b' Scale.a; positivity
  have hxn : 1 ≤ L.sc.x * D.R.n := by nlinarith
  have hw1 : L.sc.w'' D.R.n ≤ L.sc.b' := div_le_self hb'.le hxn
  have hw2 : L.sc.w'' D.R.n ≤ L.sc.b := by
    have : L.sc.w'' D.R.n = L.sc.b / (L.sc.X' * D.R.n) := by
      unfold Scale.w'' Scale.b' Scale.a; field_simp
    rw [this]; exact div_le_self hb.le (by nlinarith)
  have hWw : L.sc.w'' D.R.n ≤ W := by
    rcases hW with rfl | rfl | ⟨t, rfl⟩
    · exact hw2
    · exact le_rfl
    · have h1 := L.bT_ge t
      have h2 : (0 : ℝ) ≤ ((⌊L.sc.b' / L.sc.x⌋ : ℤ) : ℝ) := by
        exact_mod_cast Int.floor_nonneg.2 (by positivity)
      linarith
  have h1 := P.h0_ge.1
  have h2 : LevelStarExponents.h0 L ≤ L.etaSz := div_le_self hη.le (by linarith)
  have h3 := P.mteta
  have h4 : 16 * L.etaSz ≤ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz :=
    mul_le_mul_of_nonneg_right (by nlinarith) hη.le
  have h5 : (sgPlus L : ℝ) ≤ 2 * L.sc.b / LevelStarExponents.lStar L := Int.floor_le _
  have h6 : 0 < L.sc.b / LevelStarExponents.lStar L := by positivity
  have h7 : 12 * L.sc.b / LevelStarExponents.lStar L = 12 * (L.sc.b / LevelStarExponents.lStar L) := by ring
  have h8 : 2 * L.sc.b / LevelStarExponents.lStar L = 2 * (L.sc.b / LevelStarExponents.lStar L) := by ring
  have : (0 : ℝ) < n := by linarith [hn.1]
  exact_mod_cast this
end GlobalTheory.Survey.CongruenceBoundParameters
