-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_family_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:48.234894+00:00
-- url     : https://prove2.me/submissions/e67fc5fc-6981-4cf8-9b58-b3b55fc5c088

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Theorems.hex_32.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_length_of_formulas
import Theorems.hex_7e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_slope_and_length
import Theorems.hex_ca.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_character_finite
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
theorem ramified_lattice_of_length
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u → LatticeInclusionLength D u) :
    RamifiedLatticeFamily :=
  ramified_lattice_of_slope_and_length (fun _ _ Tf _ => splitAtT_of_tied Tf.atT) fun D u hF hS hA => by
    have hL := h D u hF hS hA
    obtain ⟨Tf, hC⟩ := hF
    exact ⟨slope_formula_of_character_finite hS Tf hC hA, hL⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end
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
theorem solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      HeckeIntegralLevelZero D u ∧ HeckeRamifiedLevelZero D u ∧ BranchLatticeLengths D u) : RamifiedLatticeFamily := by
  exact ramified_lattice_of_length fun D u hF hS hA => by
    obtain ⟨h4, h9, hL⟩ := h D u hF hS hA
    obtain ⟨Tf, -⟩ := hF
    exact lattice_length_of_formulas Tf h4 h9 hL
