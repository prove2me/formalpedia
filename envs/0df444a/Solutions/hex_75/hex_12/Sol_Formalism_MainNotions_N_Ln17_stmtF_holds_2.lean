-- Prove2me | solution 2 for Formalism.MainNotions.N.Ln17.stmtF_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:57.944825+00:00
-- url     : https://prove2.me/submissions/77c658e7-442d-41d6-9050-be2e2b92b806

import Mathlib
import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Definitions.hex_69.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenQuotSpanNeTopDvr
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsLiftFLeSgOfThick
import Definitions.hex_99.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArcLiftingSetup
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_92.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusStatementOfFontaine
import Theorems.hex_0c.hex_6f.Thm_Formalism_MainNotions_N_Ln17_stmt_holds
import Theorems.hex_8b.hex_55.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_C0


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
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (Dm : Formalism.MainNotions.DFamP) (L : Formalism.MainNotions.ArcLiftingSetup.LayF Dm)
    (hJ : ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52) (x : ℝ) (i : (Dm ε h0 h1).Ix x),
      UsedJ ((Dm ε h0 h1).D x i) (L ε h0 h1 x i).1 (L ε h0 h1 x i).2.1) : ArcLiftingSetup.KudlaFamilyStatement Dm L := by
  rintro ⟨CR, CA, CB, CK, Ckap, h⟩
  refine ⟨C0, fun ε h0 h1 => ?_⟩
  obtain ⟨x0, hx⟩ := h ε h0 h1
  exact ⟨x0, fun C hC x hx0 i => stmt_holds _ _ _ _ (hJ ε h0 h1 x i).a22 (hJ ε h0 h1 x i).a23 (hJ ε h0 h1 x i).c4 C hC
    CR CA CB CK Ckap (hx x hx0 i)⟩
end Formalism.MainNotions.N.Ln17
