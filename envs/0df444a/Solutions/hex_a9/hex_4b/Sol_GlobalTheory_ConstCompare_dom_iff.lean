-- Prove2me | solution 1 for GlobalTheory.ConstCompare.dom_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:20:30.08029+00:00
-- url     : https://prove2.me/submissions/757db8d9-04e5-4e3b-84c2-c41592ae8db4

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_71.hex_b0.Thm_GlobalTheory_ConstCompare_domAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) (CP : ℝ) :
    (∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DomAt D L j T.nWn CP) ↔ DimensionConstantBounds.Dom T CP := by
  unfold DimensionConstantBounds.Dom DimensionConstantBounds.DomWith DimensionConstantBounds.sizeConstantAtParamsWeight
  constructor
  · intro H
    have hm := D.R.two_le_m
    obtain ⟨a, b, c, d, e, f, -, h, i⟩ := (domAt_iff L le_rfl (by omega) _ _).1 (H 1 le_rfl (by omega))
    exact ⟨a, b, c, d, e, f, fun j h1 h2 => ((domAt_iff L h1 h2 _ _).1 (H j h1 h2)).2.2.2.2.2.2.1, h, i⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩ j h1 h2
    exact (domAt_iff L h1 h2 _ _).2 ⟨a, b, c, d, e, f, g j h1 h2, h, i⟩
end GlobalTheory.ConstCompare
