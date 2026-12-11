-- Prove2me | solution 1 for WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:27:28.495884+00:00
-- url     : https://prove2.me/submissions/12febda1-1fdc-4aea-8ef7-cbff2b936b24

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    qLt ⟨-1336, 100, by decide⟩ qNdExact ∧ qLt qNdExact ⟨-1335, 100, by decide⟩ ∧
    qLt ⟨1697, 100, by decide⟩ qNdPlug ∧ qLt qNdPlug ⟨1698, 100, by decide⟩ ∧
    qLt ⟨-1325, 100, by decide⟩ qMnExact ∧ qLt qMnExact ⟨-1324, 100, by decide⟩ ∧
    qLt ⟨1504, 100, by decide⟩ qMnPlug ∧ qLt qMnPlug ⟨1505, 100, by decide⟩ := by
  decide
