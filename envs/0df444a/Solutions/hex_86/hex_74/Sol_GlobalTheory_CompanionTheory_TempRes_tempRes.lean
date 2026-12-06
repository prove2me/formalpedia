-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TempRes.tempRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:51.082662+00:00
-- url     : https://prove2.me/submissions/a4a23edc-6034-45fc-9cbe-f48e626fd72b

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_5b.hex_f4.Thm_GlobalTheory_CompanionTheory_TempRes_tempered_resRep
import Theorems.hex_66.hex_6c.Thm_GlobalTheory_CompanionTheory_TempRes_iso_res_tw
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_b8.hex_e9.Thm_PositivityTheory_Pf1_CLGD_DescRes_WD_res_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
namespace GlobalTheory.CompanionTheory.TempRes
theorem _root_.solution : TempRes := by
  intro E E' Ω _ _ _ _ _ _ _ _ _ _ _ A w w' h h' x s
  induction x using WD.ind with
  | hP n a =>
    rw [WD.res_mk, WD.lpTw_mk, WD.lpTw_mk, WD.tempered_mk, WD.tempered_mk]
    exact ⟨fun ht => (tempered_resRep h h' (a.tw s)).mp ((iso_res_tw h h' a s).tempered ht),
      fun ht => (iso_res_tw h h' a s).symm.tempered ((tempered_resRep h h' (a.tw s)).mpr ht)⟩
end GlobalTheory.CompanionTheory.TempRes
