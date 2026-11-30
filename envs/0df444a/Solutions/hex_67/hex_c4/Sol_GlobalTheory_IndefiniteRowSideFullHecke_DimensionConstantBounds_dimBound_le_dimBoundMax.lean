-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.dimBound_le_dimBoundMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:15.735149+00:00
-- url     : https://prove2.me/submissions/680a00f0-6df0-4993-8f63-3c8e26bf2f3a

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
theorem _root_.solution (D : D7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : n0 D j ≤ dimBoundMax D := by
  unfold n0 dimBoundMax
  have : dimX D j ≤ (Finset.Icc 1 D.R.m).sup (dimX D) := Finset.le_sup (Finset.mem_Icc.2 ⟨h1, h2⟩)
  gcongr
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
