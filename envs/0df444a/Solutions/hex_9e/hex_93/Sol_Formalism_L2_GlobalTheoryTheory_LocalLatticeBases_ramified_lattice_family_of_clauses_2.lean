-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_family_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:30:14.254382+00:00
-- url     : https://prove2.me/submissions/b3589902-a83a-4347-9ff0-32ad751b3deb

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Theorems.hex_32.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_length_of_formulas
import Theorems.hex_e2.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_length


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      HeckeIntegralLevelZero D u ∧ HeckeRamifiedLevelZero D u ∧ BranchLatticeLengths D u) : RamifiedLatticeFamily :=
  ramified_lattice_of_length fun D u hF hS hA => by
    obtain ⟨h4, h9, hL⟩ := h D u hF hS hA
    obtain ⟨Tf, -⟩ := hF
    exact lattice_length_of_formulas Tf h4 h9 hL
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
