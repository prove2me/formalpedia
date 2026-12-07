-- Prove2me | solution 2 for FourierJacobi.Valuations.localFieldValuation_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:54:22.094385+00:00
-- url     : https://prove2.me/submissions/bbdde515-88a4-49ca-a818-2c23eac80262

import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Lean.Elab.Tactic.Omega
import Definitions.hex_6f.hex_36.Def_FourierJacobi_Valuations_LocalField
set_option autoImplicit false
noncomputable section
open scoped WithZero
open FourierJacobi FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem solution : localFieldValuation K 0 = ⊤ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
