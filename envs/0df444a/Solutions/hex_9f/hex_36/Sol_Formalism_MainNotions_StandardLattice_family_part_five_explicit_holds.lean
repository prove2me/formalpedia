-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.family_part_five_explicit_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:40.992893+00:00
-- url     : https://prove2.me/submissions/cc917343-5852-4a3b-a6a4-17319b34f85d

import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
import Definitions.hex_21.hex_fc.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogFactorialProductDifference
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Theorems.hex_5f.hex_03.Thm_Formalism_MainNotions_StandardLattice_part_five_explicit_eventually
import Theorems.hex_68.hex_f8.Thm_Formalism_MainNotions_StandardLattice_levelPartB_holds
import Theorems.hex_42.hex_d2.Thm_Formalism_MainNotions_StandardLattice_local_index_formulas_and_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilyVandermondeCountBound Fm := by
  intro h2 h3 _ h4B C0 CY
  have heps : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i]; exact (Fm.L 0 i).sc.eps_pos
  obtain ⟨x0, hx0⟩ := part_five_explicit_eventually eps C0 CY heps
  obtain ⟨x1, hx1⟩ := h4B C0
  refine ⟨max x0 x1, fun x hx hxx i => ?_⟩
  exact hx0 (Fm.D x i) (Fm.L x i).sc (Fm.L_eps x i)
    (by rw [Fm.L_x x i hxx]; exact le_trans (le_max_left _ _) hx) (h2 x i) (h3 x i) (local_index_formulas_and_bounds _)
    (levelPartB_holds _) (hx1 x (le_trans (le_max_right _ _) hx) hxx i)
end Formalism.MainNotions.StandardLattice
