-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:35:12.514604+00:00
-- url     : https://prove2.me/submissions/c9c370be-e9a8-4707-a984-95a60eb70ca5

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cell_one_eq_753acff69812

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (S : Type) [CommRing S] {M : Type} [AddCommGroup M] [Module (MRingOver S L) M]
    {x x' : KH.CechC S L M 1} (h : x c01 = x' c01) : x = x' := by
  funext I
  rcases I with ⟨I, hI⟩
  obtain rfl : I = c01.1 := congrArg Subtype.val (cell_one_eq ⟨I, hI⟩)
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
