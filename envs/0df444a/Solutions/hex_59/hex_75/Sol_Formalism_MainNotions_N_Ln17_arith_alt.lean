-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.arith_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:15.191753+00:00
-- url     : https://prove2.me/submissions/100cd138-9a75-4bb4-94fa-ee1215197559

import Mathlib
import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Definitions.hex_69.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenQuotSpanNeTopDvr
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsLiftFLeSgOfThick
import Definitions.hex_99.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArcLiftingSetup
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_92.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusStatementOfFontaine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {C N r m e z e' a b' S lg η bd Sgv : ℝ} (hC : 320 ≤ C) (hN : 0 ≤ N) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (he' : 0 ≤ e') (ha : 0 ≤ a) (hb' : 0 ≤ b') (hS : 0 ≤ S) (hlg : 0 ≤ lg) (hη : 0 ≤ η)
    (hbd : 0 ≤ bd) (hSg : Sgv ≤ a + b' + S + 1 + lg) (he : e ≤ 55 * Sgv + 13 * S + η * bd)
    (hz : z ≤ 4 * N * m) :
    (N + 1) * r * e + z * e' ≤ C * (N + 1) * r * (a + b' + S + 1 + lg + η * bd) + C * N * m * e' := by
  have hX : e ≤ C * (a + b' + S + 1 + lg + η * bd) := by
    have h1 : 0 ≤ η * bd := mul_nonneg hη hbd
    have h2 : e ≤ 69 * (a + b' + S + 1 + lg + η * bd) := by nlinarith
    have h3 : 0 ≤ a + b' + S + 1 + lg + η * bd := by linarith
    nlinarith
  have hNr : 0 ≤ (N + 1) * r := by positivity
  have h4 : (N + 1) * r * e ≤ (N + 1) * r * (C * (a + b' + S + 1 + lg + η * bd)) :=
    mul_le_mul_of_nonneg_left hX hNr
  have hNm : 0 ≤ N * m := mul_nonneg hN hm
  have h5 : z * e' ≤ C * N * m * e' := by
    have : z ≤ C * N * m := by nlinarith
    exact mul_le_mul_of_nonneg_right this he'
  nlinarith
end Formalism.MainNotions.N.Ln17
