-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.family_theorem_three_sigma_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:46.741134+00:00
-- url     : https://prove2.me/submissions/874500e1-bd5f-426f-a738-c066f0623b74

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Theorems.hex_8e.hex_1e.Thm_Formalism_MainNotions_StandardLattice_theorem_three_sigma_holds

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
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilySigmaStatement Fm := by
  intro hS hA hE x i
  have h := hA x i
  unfold Adm3 at h
  exact theorem_three_sigma_holds _ (hS x i).1
    (by first | exact h.2 | exact h.2.1 | exact h.2.2 | exact h.2.2.1 | exact h.2.2.2 | exact h.2.2.2.1 | exact h.2.2.2.2)
    (hE x i)
end Formalism.MainNotions.StandardLattice
