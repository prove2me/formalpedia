-- Prove2me | solution 2 for WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:25:15.614513+00:00
-- url     : https://prove2.me/submissions/a12a1f82-2a90-4940-939e-ee1beae14c16

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    qLt ⟨-1336, 100, by decide⟩ qNdExact ∧ qLt qNdExact ⟨-1335, 100, by decide⟩ ∧
    qLt ⟨1697, 100, by decide⟩ qNdPlug ∧ qLt qNdPlug ⟨1698, 100, by decide⟩ ∧
    qLt ⟨-1325, 100, by decide⟩ qMnExact ∧ qLt qMnExact ⟨-1324, 100, by decide⟩ ∧
    qLt ⟨1504, 100, by decide⟩ qMnPlug ∧ qLt qMnPlug ⟨1505, 100, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
