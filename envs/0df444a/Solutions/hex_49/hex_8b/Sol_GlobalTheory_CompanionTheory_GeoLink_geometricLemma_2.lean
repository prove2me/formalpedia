-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GeoLink.geometricLemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:42:13.812857+00:00
-- url     : https://prove2.me/submissions/71ab72e5-fa50-49fb-9fb9-005d4eb58a5b

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Definitions.hex_3a.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetOfInducedFiltration
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_T_induced_cell_semisimplification
import Theorems.hex_eb.hex_d3.Thm_P2M_GlobalTheory_T_jacquetOfInducedFiltration__5823028b6abb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoLink
namespace GlobalTheory.CompanionTheory.GeoLink
theorem _root_.solution : GlobalTheory.Published.GeometricLemma := by
  intro k _ _ _ _
  have h := GlobalTheory.T.induced_cell_semisimplification k
  have hloc := GlobalTheory.T.jacquetOfInducedFiltration' k
  first
    | exact h hloc
    | exact h.mpr hloc
    | exact ⟨h, hloc⟩
    | exact ⟨hloc, h⟩
    | exact hloc.mpr h
    | exact hloc h
    | exact hloc
end GlobalTheory.CompanionTheory.GeoLink
