-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weight_lattice_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:58:06.563137+00:00
-- url     : https://prove2.me/submissions/8160c527-8fd3-4411-b18d-2afe42b1ee56

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) : WeightLatticeInclusions D u :=
  fun w hw hs v => ⟨lattice_le_weight_lattice_of_shift D u Tt w hw hs v, pow_smul_lattice_le_weight_lattice_top D u Tt w hw hs v⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
