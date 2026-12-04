-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.weight_lattice_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:50.342261+00:00
-- url     : https://prove2.me/submissions/93384d2b-f2f6-413f-bb17-e6db61c52441

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_15.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_lattice_le_weight_lattice_of_shift
import Theorems.hex_cb.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_pow_smul_lattice_le_weight_lattice_top
import Theorems.hex_05.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_le_weight_lattice_of_shift
import Theorems.hex_cb.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_smul_lattice_le_weight_lattice_top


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
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tt : Forms0 D u) : WeightLatticeInclusions D u :=
  fun w hw hs v => ⟨lattice_le_weight_lattice_of_shift D u Tt w hw hs v, pow_smul_lattice_le_weight_lattice_top D u Tt w hw hs v⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
