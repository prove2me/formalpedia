-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_slope_and_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:57:12.837286+00:00
-- url     : https://prove2.me/submissions/27cf4ec4-d3dc-4975-bf0c-0930bfa66b1a

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Theorems.hex_36.hex_76.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_free_rank_model_of_split
import Theorems.hex_d2.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rank_level_zero_pos
import Theorems.hex_00.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_free_model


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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hs : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → SplitAtT Tf.atT)
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u →
      RamifiedSlopeFormula D u ∧ LatticeInclusionLength D u) : RamifiedLatticeFamily :=
  ramified_lattice_of_free_model fun D u hF hS hA => by
    obtain ⟨Tf, hC⟩ := hF
    exact ⟨free_rank_model_of_split Tf hA (hs D u Tf hC), rank_level_zero_pos Tf hA, h D u ⟨Tf, hC⟩ hS hA⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
