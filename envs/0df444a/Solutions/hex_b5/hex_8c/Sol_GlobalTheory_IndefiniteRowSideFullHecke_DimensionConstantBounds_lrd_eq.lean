-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.lrd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:29:12.120376+00:00
-- url     : https://prove2.me/submissions/9cf2f0dd-71c9-4bd8-a281-a9ce86a7ac73

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_f_pos
import Theorems.hex_dc.hex_b9.Thm_Formalism_BasicNotions_logdE_eq_rd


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
theorem _root_.solution (D : D7) : lrd D = logdE D / (2 * (D.R.f : ℝ)) := by
  have hf : (0 : ℝ) < D.R.f := by exact_mod_cast f_pos D
  rw [logdE_eq_rd]; unfold lrd; field_simp
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
