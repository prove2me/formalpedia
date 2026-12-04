-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slope_formula_of_diamonds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:54.250488+00:00
-- url     : https://prove2.me/submissions/659c1fa3-521e-47ca-8496-b5849f030723

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_44.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_lattice_level_zero_ne_bot
import Theorems.hex_93.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slice_map_bijective
import Theorems.hex_78.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slice_mem_lattice_iff
import Theorems.hex_bd.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slope_formula_of_compatible_slice
import Theorems.hex_5f.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slice_summands_orthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable (D : D7) (u : D.what₂.Word)
open Classical Formalism.L2.Forms
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (Tf : Forms0 D u) (hA : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf)
    (hO : MetricOrthogonalClasses D u) (hI : DiamondIsometry D u) : RamifiedSlopeFormula D u := slope_formula_of_compatible_slice D u hS Tf hE (t2sW Tf hE) (slice_map_bijective Tf hE hA) (slice_summands_orthogonal hA hO hI Tf hE)
    (slice_mem_lattice_iff Tf hE hA) (lattice_level_zero_ne_bot Tf hA)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
